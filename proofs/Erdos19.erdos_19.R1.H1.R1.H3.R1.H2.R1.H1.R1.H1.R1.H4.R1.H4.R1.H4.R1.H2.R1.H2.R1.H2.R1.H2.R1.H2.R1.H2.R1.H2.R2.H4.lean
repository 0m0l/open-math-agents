import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def tree4108 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    branch [
    branch [
    share 0x467521865a392a6475819704231498354987a698a45760132023510 (packedPaletteRows 0 0x0),
    share 0x463651247a28736489987615a5a8942037895495a41750321102360 (packedPaletteRows 0 0x0),
    share 0x2467174525806a9345a239847a947158a20761958a3730163162540 (packedPaletteRows 1 0x11840),
    reject 1,
    reject 1,
    share 0x03645213759904aa78a6172898a615948a375075962751432203410 (packedPaletteRows 0 0x0),
    share 0x69048267a52019317a74851695638a32975860a5647751234304210 (packedPaletteRows 0 0x0),
    share 0x58634247a092718695604815a15a932a0936879876a751234304210 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    reject 0,
    reject 3,
    share 0x374a8a930109386172798462a879565136789056287065412215340 (packedPaletteRows 1 0xd420),
    reject 1,
    reject 1,
    share 0x526435a175794492a574396816189a9a8642708a736761023023510 (packedPaletteRows 0 0x0),
    share 0x59621446834684a75162a09787395a8357a19489a25751032032160 (packedPaletteRows 0 0x0),
    reject 1],
    reject 0,
    reject 0,
    reject 3,
    reject 3,
    branch [
    reject 1,
    reject 1,
    share 0x36153730926857849a89071a6a9247a076835478a64644251501320 (packedPaletteRows 1 0x13840),
    share 0x656539242057341a86a784963816a42a40895149a58781023312560 (packedPaletteRows 0 0x0),
    share 0x637054552864147a695a9870243a896983a7142496a781032123650 (packedPaletteRows 0 0x0),
    reject 3],
    reject 0,
    reject 1,
    reject 1,
    reject 1,
    reject 0,
    branch [
    ],
    branch [
    ],
    reject 0,
    reject 3,
    reject 1],
    branch [
    branch [
    share 0x45156342722a489819a87605197a86908567436a749760321315420 (packedPaletteRows 0 0x0),
    reject 0,
    reject 1,
    reject 0,
    share 0x586a0328324a397947a64150879a85215690876715a751234041230 (packedPaletteRows 0 0x0),
    reject 0,
    reject 3,
    reject 1],
    branch [
    share 0x46951289a327148a63954370a27a5985a1764978536730123045120 (packedPaletteRows 1 0xdc00),
    share 0x4639578314852939a16a02476756a86a42978557a18720231104930 (packedPaletteRows 1 0x11500),
    share 0x4517862016395273a5654819a749589a63804789746760321241350 (packedPaletteRows 1 0x13440),
    reject 1,
    reject 1,
    share 0x5667053294325a019783a89577a8642814a96094681741243013250 (packedPaletteRows 0 0x0),
    share 0x6a543a31809836547896520a47926a8215076996718751234042130 (packedPaletteRows 0 0x0),
    share 0x0a6534859541726689a38071a9617894a8207673a95761423203410 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    reject 0,
    reject 3,
    share 0x549a811267a14387425798684a793756a8907692354643012052310 (packedPaletteRows 1 0x13c00),
    reject 1,
    reject 1,
    share 0x5763959a282466a414172898174a64985370438a675721032035610 (packedPaletteRows 0 0x0),
    share 0x5a6824239768546a73157497298a69a05418487361a751023013620 (packedPaletteRows 0 0x0),
    reject 1],
    reject 0,
    reject 0,
    reject 3,
    reject 3,
    branch [
    reject 1,
    reject 1,
    share 0x531a276098a7196842740a5a9186857304a97256938644312052310 (packedPaletteRows 1 0x13840),
    share 0x5356a03964957947868142aa7843418950a74762a89781032216530 (packedPaletteRows 0 0x0),
    share 0x5257a7a68190546814812676439a30768459498523a761032342510 (packedPaletteRows 0 0x0),
    reject 3],
    reject 0,
    reject 1,
    reject 1,
    reject 1,
    reject 0,
    branch [
    ],
    branch [
    ],
    reject 0,
    reject 3,
    reject 1],
    reject 23,
    branch [
    branch [
    share 0x467526573868394a2179a31584a8915180469794a72713102025630 (packedPaletteRows 0 0x0),
    share 0x4617593854a28469a4767921593185805a6793567a87a1302203410 (packedPaletteRows 1 0x13900),
    share 0x7a162590337a1849136439a28879a6a684597025647850152472130 (packedPaletteRows 1 0x13420),
    reject 1,
    reject 1,
    share 0x63592458a816a747351791648a2764a578096248953761203032510 (packedPaletteRows 0 0x0),
    share 0x695736245517484582a87a961a319630987a6484a92761302203510 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    reject 0,
    reject 3,
    share 0xa63181274709a59535a378247536658403a958a2916340142268170 (packedPaletteRows 1 0x11402),
    reject 1,
    reject 1,
    share 0x576a349616827a18982354a498534a5071694976851751302024630 (packedPaletteRows 0 0x0),
    share 0x5764132683492a8a9695871a47519065487a437a952751302206310 (packedPaletteRows 0 0x0),
    reject 1],
    reject 0,
    reject 0,
    reject 3,
    reject 3,
    branch [
    reject 1,
    reject 1,
    share 0x93267185a8232953787642a21a967639048134a8695641405051320 (packedPaletteRows 0 0x0),
    share 0xa45682961327671a383a0595731a306985473847a925a1042248610 (packedPaletteRows 0 0x0),
    reject 3],
    reject 0,
    reject 1,
    reject 1,
    reject 1,
    reject 0,
    branch [
    ],
    reject 0,
    reject 3,
    reject 1],
    branch [
    branch [
    share 0x46a834198a5239802641927455476a516a37987596a763012021340 (packedPaletteRows 1 0x15c00),
    share 0x243581967a75287a632a6134587a4612860947924a8643015051230 (packedPaletteRows 1 0x15420),
    reject 1,
    reject 1,
    share 0x685a7a94523649498366247514768a913507a871289751032012360 (packedPaletteRows 0 0x0),
    share 0x7582a3143245608937663789a8637aa6209841a9175641425051230 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0x462a8a7143530816547635a7975289792654a8864a1750321102430 (packedPaletteRows 0 0x0),
    share 0x45197248a758a4465620593786a593378169a49286a760312302150 (packedPaletteRows 0 0x0),
    reject 1,
    reject 1,
    share 0x6557a8324809316a7a9920746a47683169058a29578761432012340 (packedPaletteRows 0 0x0),
    share 0x0256712387304a5916471895a986578a3569706a982751342402310 (packedPaletteRows 0 0x0),
    share 0x0725854653a96187a681537092a197960a84529478a761423302410 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0x3476183a17895472a9353796469a839a246780546a8641025051230 (packedPaletteRows 0 0x0),
    share 0x6795a122681a93485a826304934576481697a55a987973012042130 (packedPaletteRows 1 0x11810),
    reject 1,
    reject 1,
    share 0x5a6534a783872141925347956685a462184a7097168741023063250 (packedPaletteRows 0 0x0),
    share 0x6723594245384869758246a711a459397a6150a8769761032012340 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0x4355941a676854a167419382a8a29727865094a3896761023203510 (packedPaletteRows 2 0x272011840),
    share 0xa1956478923196938172504868435a7a680549652478573120a2130 (packedPaletteRows 1 0xd900),
    share 0x37827631052384759a81a90638637a9420a76865497641425051230 (packedPaletteRows 0 0x0),
    share 0x696542a31704354596858746aa58672410a87978193781023392150 (packedPaletteRows 0 0x0),
    share 0x4a5821940623a775843937056679a87160892479148643125051230 (packedPaletteRows 0 0x0),
    share 0x4653a785520614468218793a5574a9a417689293874761023203150 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    share 0x4216714879973a5a3534a2687869256a85419065849750213306120 (packedPaletteRows 0 0x0),
    share 0x529761837342a9a8606189753974a88652409a7a164643421051230 (packedPaletteRows 0 0x0),
    share 0x5286735571091a2668a93a045a91874820957646987761423043210 (packedPaletteRows 0 0x0),
    share 0x57a6438962037489a054927a1965183a01897627a68761432102340 (packedPaletteRows 0 0x0),
    share 0x029a546757904a8716a4289357635835a9816018267751432302140 (packedPaletteRows 0 0x0),
    share 0x4079aa2653612881568394107a589724860a957359a761243034210 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 1,
    share 0x27657892928376a9543a16758134a6189a6720482a9643015501230 (packedPaletteRows 0 0x0),
    share 0x6975a24246583a43985527946a51874036791a7a918761032102350 (packedPaletteRows 0 0x0),
    share 0x695244828531437a5520697a87a5943487a961a9874761032102350 (packedPaletteRows 0 0x0),
    share 0x2536485658734a19767452a937a89692814a6097a48761023302150 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 1,
    reject 1,
    share 0x573532696a01974178584602a98a148467a593a5287761032243510 (packedPaletteRows 0 0x0),
    share 0x56978a1308254a519653a947246a7929748a6071368781023263150 (packedPaletteRows 0 0x0),
    share 0x285609634718495a1598a23067465a7219a584a8397751023342160 (packedPaletteRows 0 0x0)],
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    branch [
    ],
    branch [
    ],
    branch [
    ],
    branch [
    ],
    reject 1],
    branch [
    reject 0,
    branch [
    reject 3,
    share 0x8361207a1947938327a84294537639658a4095a8416a90152265170 (packedPaletteRows 2 0x1b8007402),
    reject 1,
    reject 1,
    share 0x6752641854937289731a854a69144270685943859a6751203036210 (packedPaletteRows 0 0x0),
    share 0x645769535734a682432918a178a9895410674a89726761302021530 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    reject 3,
    share 0x36951468a475218562387497a398a1793640423a796761052023150 (packedPaletteRows 1 0x13c00),
    reject 1,
    reject 1,
    share 0x34850a9421836a7389257618317a309657488729653571402629410 (packedPaletteRows 0 0x0),
    reject 1],
    reject 3,
    branch [
    reject 1,
    share 0x162459a386981717a7a124947816870395467296438640352502310 (packedPaletteRows 0 0x0),
    share 0x39a65186652047a84241937587a97643089a47913a8740251321650 (packedPaletteRows 0 0x0),
    share 0x6385923259a47674a49582141a896170489a48a6357751203013620 (packedPaletteRows 0 0x0),
    share 0x53497916682104a85583a71756a974958a6246a37597a1203023410 (packedPaletteRows 0 0x0),
    share 0x2583aa616985049687249355843a649157a84a67921751302021630 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 1,
    share 0x273916145472427891892a662a79a06483577985364643051501320 (packedPaletteRows 0 0x0),
    share 0x6465058271635918a82a3973871a305978468a32654a91402742510 (packedPaletteRows 0 0x0),
    share 0x7743928657136a3516412896589a3980764552a64933914020a2710 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 1,
    reject 1,
    share 0xa8261a59780362a319315a743976305789465978624741402625810 (packedPaletteRows 0 0x0),
    share 0xa8997475392a8524378106a27a84348710699a51684641325051320 (packedPaletteRows 0 0x0)],
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    branch [
    ],
    branch [
    ],
    branch [
    ],
    reject 1],
    branch [
    reject 0,
    reject 0,
    branch [
    reject 3,
    reject 3,
    reject 1,
    reject 1,
    share 0x635979251364a8745a73429281a7456891a0481a7567a1023063520 (packedPaletteRows 0 0x0),
    share 0x5468250787613496713489aa576496a54280428a9357a1023935210 (packedPaletteRows 0 0x0),
    reject 1],
    reject 3,
    reject 3,
    branch [
    reject 1,
    reject 1,
    share 0x579a22381689267860a3541415678a4672592839a57641043503210 (packedPaletteRows 0 0x0),
    share 0x6a258343455298876932a7479a1440a7915845817a6761023103520 (packedPaletteRows 0 0x0),
    share 0x69886a542341452530a7298a7965671598a4419a876751032206130 (packedPaletteRows 0 0x0),
    share 0x36a5954187268745738194a9a7816248a9504a23756791023603210 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 1,
    reject 1,
    share 0x5368a9656a2934721034879947a87489106548a6712741032125630 (packedPaletteRows 0 0x0),
    share 0x5482378167a2946690a8537a3564576190844157a82761032245130 (packedPaletteRows 0 0x0),
    share 0x32760965a8149185742910a546a7a3547968427a836781032652310 (packedPaletteRows 0 0x0)],
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    branch [
    ],
    branch [
    ],
    branch [
    ],
    branch [
    ],
    reject 1],
    branch [
    reject 0,
    reject 0,
    reject 0,
    reject 3,
    reject 3,
    reject 3,
    branch [
    reject 1,
    reject 1,
    reject 1,
    share 0x04a219753819a3958287604a76158904367565482a9951342602310 (packedPaletteRows 0 0x0),
    share 0x694701273a7a2186a28591384365397856405397a84a41042529710 (packedPaletteRows 0 0x0)],
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    branch [
    ],
    branch [
    ],
    branch [
    ],
    reject 1],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    branch [
    share 0x867913a203699783212a846645a8390845a73a14579645271501320 (packedPaletteRows 0 0x0),
    share 0xa97259756856431645792088a57434680971428163a781032142350 (packedPaletteRows 0 0x0)],
    branch [
    ],
    branch [
    ],
    branch [
    ],
    reject 3],
    reject 0,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 0,
    branch [
    ],
    branch [
    ],
    branch [
    ],
    reject 0,
    reject 3,
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4108 : Classical.choose (branch_form_goal 1 6 [4108]) :=
  from_hybrid_multiple_tree 1 6 [4108] tree4108 (by decide +kernel)

private def tree4116 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 7,
    reject 15,
    branch [
    branch [
    share 0x46178549755326a08965a1784239486481297a92673723210031650 (packedPaletteRows 0 0x0),
    share 0x3a94267581a0894139a8305412796475a4326845376866129205a10 (packedPaletteRows 0 0x0),
    reject 1,
    reject 1,
    share 0x6a5729645378a04298663158474a96382479a51475a751320013260 (packedPaletteRows 0 0x0),
    share 0x5a7656736314a04978a4382571824982a495674698a751320012630 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0x4616945a825709345a737419a697585278163aa8625781230301240 (packedPaletteRows 0 0x0),
    share 0x9a61576a874185983834219a75394a70a4926845367830125207610 (packedPaletteRows 1 0xdc00),
    reject 1,
    reject 1,
    share 0x6257694a5936074a891874a648126547253819a3895751320012360 (packedPaletteRows 0 0x0),
    share 0x6759284353170a549a2546814a87562396748186a97761320012350 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0x36271a6534483741936a4890675789871492a6958a2762015025130 (packedPaletteRows 0 0x0),
    share 0x543a968627891a71425978467a5296716405988437a642013053120 (packedPaletteRows 1 0x9408),
    reject 1,
    reject 1,
    share 0x9264931840374a63957a24683647527821695a37a51781820501940 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    reject 19,
    reject 19,
    share 0x2a1766947328a04823a85a276948295739846a67451641530051320 (packedPaletteRows 0 0x0),
    share 0x6945237a5805a442681589437aa679342196787a981761320103250 (packedPaletteRows 0 0x0),
    share 0x5287a314a736204a98664138976495a829745197685641320051230 (packedPaletteRows 0 0x0),
    reject 19],
    branch [
    reject 1,
    share 0xa6735169308124985285073a5a872915a98736734567302144a6120 (packedPaletteRows 0 0x0),
    share 0x597281394a063747a382549676a985874a5192a1487641320502130 (packedPaletteRows 1 0x15840),
    share 0x6935824a8945027a55a1678945a36723794618187a4761230013250 (packedPaletteRows 0 0x0),
    share 0x6a8357945916a0481489657a4739623217849557482751230023160 (packedPaletteRows 0 0x0),
    share 0x5534a25969a02887a87614594916737289143a6487a761230301250 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 1,
    share 0x36148a472190a925853a1287485a939a47653153674972610034620 (packedPaletteRows 0 0x0),
    share 0x98532316405732a789a76415651893a639524779463561820409210 (packedPaletteRows 0 0x0),
    share 0x66920307478556a792385614451a8689234a1785437751920412960 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 1,
    reject 1,
    share 0x565918300769948a67264a856a4273a827451971849431320952160 (packedPaletteRows 0 0x0),
    share 0xa638693274a04238a31674897851391489257697465645210051230 (packedPaletteRows 0 0x0)],
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    branch [
    ],
    branch [
    ],
    branch [
    ],
    reject 1],
    reject 15,
    branch [
    reject 0,
    reject 0,
    branch [
    reject 3,
    reject 3,
    reject 1,
    reject 1,
    share 0x5a625340402598798a371476948a274963a5316a975a71820316280 (packedPaletteRows 0 0x0),
    reject 1],
    reject 3,
    reject 3,
    branch [
    reject 1,
    reject 1,
    share 0x5237a8471690a4295642a74798656981375a7156943643210053120 (packedPaletteRows 0 0x0),
    share 0x729863148a25975438a7165417935024673a46a3895671029504210 (packedPaletteRows 0 0x0),
    share 0x4328636054095746715a397a598679a15283529a178a81820371260 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 1,
    reject 1,
    share 0x3943657845208a47a1846545673982356791612a983561920013240 (packedPaletteRows 0 0x0),
    share 0x4763078573043a8892a61772158aa46352193a82965a21920519370 (packedPaletteRows 0 0x0)],
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    branch [
    ],
    branch [
    ],
    branch [
    ],
    reject 1],
    branch [
    reject 0,
    reject 0,
    reject 0,
    reject 3,
    reject 3,
    reject 3,
    branch [
    reject 1,
    reject 1,
    reject 1,
    share 0x7274916405564a352918374529783a5467817863594981820301620 (packedPaletteRows 0 0x0)],
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    branch [
    ],
    branch [
    ],
    reject 1],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    branch [
    share 0x4685910968974a3a5042715917a37a394562a623549451278802610 (packedPaletteRows 0 0x0)],
    branch [
    ],
    branch [
    ],
    reject 3],
    reject 0,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 0,
    branch [
    ],
    branch [
    ],
    reject 0,
    reject 3,
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4116 : Classical.choose (branch_form_goal 1 6 [4116]) :=
  from_hybrid_multiple_tree 1 6 [4116] tree4116 (by decide +kernel)

private def tree4226 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    branch [
    branch [
    share 0x962176524a780392379a31586448758196257aa8249640341501230 (packedPaletteRows 1 0xf840),
    share 0x48714352863907a4a759162048a845671325a96a587723201561340 (packedPaletteRows 1 0x13810),
    share 0x419897258a539a8317962a40854537534a197676243576201062180 (packedPaletteRows 0 0x0),
    share 0x64237563957268041a255467a9a489981a473597a18751302013260 (packedPaletteRows 0 0x0),
    share 0x6273816a4564749a71593860a279588439257a15a94751203023160 (packedPaletteRows 0 0x0),
    share 0x94a5507582a34436986751890247a929317a487416a7a1203821350 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 9,
    share 0x8361585a74936a4279982413574928795308a1634753a2061105620 (packedPaletteRows 0 0x0),
    share 0xa785093466520654a968479291768a291538a43a841841072217560 (packedPaletteRows 0 0x0),
    share 0x154392452068a9782561a374a6971379264a858a695643017501230 (packedPaletteRows 0 0x0)],
    reject 7,
    reject 7,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    branch [
    ],
    reject 7,
    branch [
    ],
    reject 1],
    branch [
    branch [
    share 0x5a684a7930937287529a357064614a2801569779148641432051230 (packedPaletteRows 1 0x13840),
    share 0xa1479135832478656795a6240382a98759a41369a58592041301720 (packedPaletteRows 0 0x0),
    share 0x671a47468298178365a810235935963957a26856374350412204710 (packedPaletteRows 1 0x11810),
    share 0x4a891a16407328a7562393786489746249580a75691645132051230 (packedPaletteRows 0 0x0),
    share 0x59343662a68744a785670458a17519a417392882a59751023102360 (packedPaletteRows 0 0x0),
    share 0x91263980742a676384461790357418280759a6a5798645132051230 (packedPaletteRows 0 0x0)],
    reject 16,
    branch [
    reject 1,
    reject 1,
    reject 27,
    share 0x052a389a168702489554197836673a2a6794089615a761342401230 (packedPaletteRows 0 0x0),
    reject 16,
    share 0x543526a7490783a602a581678a92670935a84167159761243104320 (packedPaletteRows 0 0x0),
    share 0x72418a6532a877696a8592036459065973184a98a67791234304120 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 1,
    reject 1,
    share 0x524846a753671439586702195a8a49a392864797a48761023102350 (packedPaletteRows 0 0x0),
    reject 16,
    share 0x864aa372815493716379284a5469576194a208a6875751032206130 (packedPaletteRows 0 0x0)],
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    branch [
    ],
    reject 16,
    branch [
    ],
    branch [
    ],
    reject 1],
    branch [
    branch [
    share 0x52781aa7346a8327469838965a17491649057895674643201051230 (packedPaletteRows 0 0x0),
    share 0x612863a59a5872087694123a3759813917658a36547572401049620 (packedPaletteRows 0 0x0),
    share 0x361739274875378a695a3804842a69924a617598146641025502130 (packedPaletteRows 0 0x0),
    share 0xa694353468a7045798201796718a9279256134736549a1082213580 (packedPaletteRows 0 0x0),
    share 0x7689263392a787943a83190587514614075869a8247645241051230 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 35,
    reject 36,
    share 0x6358a99215284174185aa9786243595a740638764a5741203063120 (packedPaletteRows 0 0x0),
    share 0x54a3715142968486572a3671649a69358a024797a58761203023510 (packedPaletteRows 0 0x0),
    share 0x973856168925345a273a584649a75426a90871746a1761302041230 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 1,
    reject 27,
    share 0x6742966415a2849a85357a694197833257048a8a174751302031260 (packedPaletteRows 0 0x0),
    share 0x5328965a445a9748a673814892636928570a411a769761302012530 (packedPaletteRows 0 0x0),
    share 0x43a9791693784568a8265442573a52481a097676419761302052130 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 1,
    reject 1,
    share 0x7327094956137327a89543a14635a946205978a1486a51082814230 (packedPaletteRows 0 0x0),
    share 0x82953069247573a97695319317867a82341605576a4651082418290 (packedPaletteRows 0 0x0)],
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    branch [
    ],
    branch [
    ],
    branch [
    ],
    reject 1],
    reject 7,
    reject 7,
    branch [
    reject 21,
    branch [
    share 0x5a370934785405712823867483469a96a523171853a781902219540 (packedPaletteRows 0 0x0),
    share 0x975a34652786176238a3974538479a42850a16a5438a51092109270 (packedPaletteRows 0 0x0)],
    reject 7,
    reject 7,
    branch [
    share 0x4964357520a94a752998a0639615838136742aa6715671802218490 (packedPaletteRows 0 0x0),
    reject 7],
    branch [
    ],
    reject 7,
    branch [
    ],
    branch [
    ]],
    branch [
    reject 1,
    reject 19,
    reject 19,
    reject 19,
    branch [
    share 0x7a1294308579a429a7731860456483940128a7a5869645312051230 (packedPaletteRows 0 0x0),
    reject 19,
    share 0x68a679187964758a83247056a28369421503a71a349a51592042180 (packedPaletteRows 0 0x0)],
    branch [
    ],
    reject 19,
    branch [
    ],
    branch [
    ],
    reject 19],
    branch [
    reject 1,
    reject 1,
    reject 9,
    branch [
    share 0x7259833476a09721a5516a83a5476165207948a64576a1392014230 (packedPaletteRows 0 0x0),
    share 0xa6383648a9568149526743542786479021358a7351a341092502160 (packedPaletteRows 0 0x0)],
    branch [
    share 0x48397a40671a346578520981a32659562049781745a7a1832012430 (packedPaletteRows 0 0x0),
    share 0x765893069788453a42a75995a213a892150764876415a1032142830 (packedPaletteRows 0 0x0)],
    branch [
    ],
    branch [
    ],
    branch [
    ],
    branch [
    ]],
    reject 7,
    reject 7,
    branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    branch [
    ],
    branch [
    ],
    reject 7,
    branch [
    ]],
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    branch [
    ],
    branch [
    ],
    reject 7,
    branch [
    ],
    branch [
    ],
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4226 : Classical.choose (branch_form_goal 1 6 [4226]) :=
  from_hybrid_multiple_tree 1 6 [4226] tree4226 (by decide +kernel)

private def tree4228 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 0,
    reject 16,
    branch [
    reject 3,
    reject 16,
    reject 27,
    branch [
    reject 1,
    reject 1,
    reject 1,
    share 0x479886195606291328593a943a2857a3286153627a4261704054790 (packedPaletteRows 0 0x0)],
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    branch [
    ],
    branch [
    ],
    reject 1],
    reject 7,
    reject 7,
    reject 3,
    reject 19,
    branch [
    reject 1,
    reject 1,
    reject 9,
    reject 19,
    branch [
    share 0x9a714a55786a8361834207518934306594a2462a935751298402610 (packedPaletteRows 0 0x0)],
    branch [
    ],
    branch [
    ],
    reject 19],
    reject 7,
    reject 7,
    branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    branch [
    ],
    reject 7,
    branch [
    ]],
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    branch [
    ],
    reject 7,
    branch [
    ],
    branch [
    ],
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4228 : Classical.choose (branch_form_goal 1 6 [4228]) :=
  from_hybrid_multiple_tree 1 6 [4228] tree4228 (by decide +kernel)

private def tree4736 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    branch [
    branch [
    ],
    reject 15,
    reject 7],
    branch [
    ],
    reject 15,
    reject 7,
    branch [
    ],
    reject 3]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4736 : Classical.choose (branch_form_goal 1 6 [4736]) :=
  from_hybrid_multiple_tree 1 6 [4736] tree4736 (by decide +kernel)

private def tree6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6148 : Classical.choose (branch_form_goal 1 6 [6148]) :=
  from_hybrid_multiple_tree 1 6 [6148] tree6148 (by decide +kernel)

private def tree6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6272 : Classical.choose (branch_form_goal 1 6 [6272]) :=
  from_hybrid_multiple_tree 1 6 [6272] tree6272 (by decide +kernel)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2.H4 := by
  apply (Classical.choose_spec (cover_form_goal 1 6 [] [4108, 4116, 4226, 4228, 4736, 6148, 6272])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 1 6 [4108])).mp certify4108 ht
  · exact (Classical.choose_spec (branch_form_goal 1 6 [4116])).mp certify4116 ht
  · exact (Classical.choose_spec (branch_form_goal 1 6 [4226])).mp certify4226 ht
  · exact (Classical.choose_spec (branch_form_goal 1 6 [4228])).mp certify4228 ht
  · exact (Classical.choose_spec (branch_form_goal 1 6 [4736])).mp certify4736 ht
  · exact (Classical.choose_spec (branch_form_goal 1 6 [6148])).mp certify6148 ht
  · exact (Classical.choose_spec (branch_form_goal 1 6 [6272])).mp certify6272 ht
