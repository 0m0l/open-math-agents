import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def tree4164 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    branch [
    share 0x35962a738396849a4a76174150386a5752183448519811206045270 (packedPaletteRows 3 0x4f001f0215420),
    share 0x2a379a1446878520956828923a5213a917a93843567650145071420 (packedPaletteRows 3 0x1f001e440f208),
    share 0x36156a7994725a8124575310494836a94a25379847a871206036210 (packedPaletteRows 1 0xb208),
    share 0x3579652a84621749482737134086987346891aa5369861205015270 (packedPaletteRows 1 0x15810),
    share 0x9178812663438297549a8590474613952a54685a768643201051230 (packedPaletteRows 1 0xfc00),
    share 0x36755286a9445718a35780246942976314a97818a95891203302160 (packedPaletteRows 1 0xdc00),
    share 0x624759a8630284453a238a921676a15917849334765a90150137420 (packedPaletteRows 3 0x1700230205408),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x75625964897425733412a380a9413a583a98578a315871206016240 (packedPaletteRows 0 0x0),
    share 0x02a66834585096734583987a266923715a37987943597124110a460 (packedPaletteRows 0 0x0),
    share 0x5a69428736253439a86748609146759a738a2119783851205017260 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0x361595a783142a694829a72430865837a9683474639861205045120 (packedPaletteRows 2 0x27400f810),
    share 0x785961322a3394802456992a677842817936461a875640154051320 (packedPaletteRows 2 0x228413202),
    share 0x351627685894932135478240594a579a74284719a838a1206036150 (packedPaletteRows 2 0x1b400d202),
    share 0x351462a586aa8917496717603428473673892a78439891205205160 (packedPaletteRows 3 0x2f002aa013420),
    share 0x36594827285173097925a4a9864635604187938a761870123164250 (packedPaletteRows 1 0xbc00),
    share 0x3678512a41795246a687239084948aa463974857a16851205097120 (packedPaletteRows 1 0xdc00),
    share 0x2515748a738a9247823893107a94a5a298577621945643104051230 (packedPaletteRows 1 0x13810),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x79056403a4768429438a6695a7a67125189451a9374871230215360 (packedPaletteRows 0 0x0),
    share 0x5765a2618483693415a7864059379aa2978449a3512831203042160 (packedPaletteRows 0 0x0),
    share 0xa59a26397782414197a79680a243566341878753694341205085120 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0x359626758a17248967a7143069418973a892363a658851205031270 (packedPaletteRows 2 0x27800b408),
    share 0x36957a7258324987a8674310595a961245384169a38861206041270 (packedPaletteRows 2 0x27800b202),
    share 0x981a7872398a36144355a1866259a7659374364a597544102062310 (packedPaletteRows 3 0x3e800a8111402),
    share 0x351762434a5584796a97a9806547958192684a3a724861203013250 (packedPaletteRows 2 0x2b0213410),
    share 0x367a56298342158aa347548039537418275a496a571841206016230 (packedPaletteRows 1 0x13402),
    share 0x839496213567190845318a5776a4232a786567359a45a2140072910 (packedPaletteRows 0 0x0),
    share 0x6813522097a6483462a7810546795189237a74a8396a40154572310 (packedPaletteRows 2 0x270211408),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x7a5664233672817494a5806334a589539817412953787120a015260 (packedPaletteRows 0 0x0),
    share 0x5468323a9523718a9769408337156421764a46587a18a1205046230 (packedPaletteRows 0 0x0),
    share 0xa695127349780a534042783654a782895a737863945431261061920 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0x35127867835a2894493a6650943743a79a45866a958841201701230 (packedPaletteRows 2 0x1b020b420),
    share 0x79596756821267034a8291438631487948397636547832150041520 (packedPaletteRows 2 0x2b1015420),
    share 0x351874562736241586a75098a44a7389492a363a486891201607250 (packedPaletteRows 2 0xf020b408),
    share 0x4a65726813579474389629108a589362978451347659a2103051720 (packedPaletteRows 2 0x130211408),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    branch [
    ],
    branch [
    ],
    share 0x323408a64973656158394085175829745a679357983781202912640 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0x351474a78352a961497166503948864767853968937891202205140 (packedPaletteRows 3 0x56202b0213420),
    share 0x6742a684397156085a9729847635645039878243a95970121153260 (packedPaletteRows 3 0x1e202a840f402),
    share 0x354251067a519a4887978049563947a736484278163891202632150 (packedPaletteRows 2 0x1b1015480),
    share 0x68725a7851964aa286994650833465a03957549273a490121137260 (packedPaletteRows 2 0x1f8011402),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x9a81362a6799357265a43860472456843597317a485752101081320 (packedPaletteRows 0 0x0),
    branch [
    ],
    share 0x5634078a47925347586a409681879451879a82a951762120231a540 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0x561769872539851a32a74806299a2387479a56356478a1401406520 (packedPaletteRows 3 0x16200a8415408),
    share 0x985262a5a7914503a93483149635464a6817467928a681720017250 (packedPaletteRows 0 0x0),
    share 0x609a1584726860713454a597713a942849659426853851230732610 (packedPaletteRows 0 0x0),
    share 0x945217379627a85894a816578a4629a6893573a8649641204051320 (packedPaletteRows 2 0x2a8107402),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x43725216949a80516926785a8a5371754689983a564681023043210 (packedPaletteRows 0 0x0),
    share 0x52417453839427943a2702852a589668a9748793654781601601320 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0x3584948617323618a74750934846a79571563895a76861202209140 (packedPaletteRows 2 0x2b020b480),
    share 0x3581a4569377142a695750698a738549387a4287163862102a03150 (packedPaletteRows 1 0x13880),
    share 0x90867604127a71963453a856613584458a7274a2981852130932760 (packedPaletteRows 0 0x0),
    share 0x864a9533a796053565287614a71498124a7571824a9952130082360 (packedPaletteRows 2 0x13800d408),
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    branch [
    ],
    branch [
    ],
    share 0x523856593632146a89406a733487a97a9415a149785481202705130 (packedPaletteRows 0 0x0),
    reject 1],
    branch [
    share 0x35458a16789a3524498727603485735627a96846a79891201601230 (packedPaletteRows 1 0x7880),
    share 0x62549169a6378052752a8382a923487989a74643567840131701520 (packedPaletteRows 1 0x15880),
    share 0x3a8591275344956264a6709385453a8724a879879a4862101703250 (packedPaletteRows 1 0x13900),
    share 0x352971a951a908784515438279a978328736a5437568a2140043120 (packedPaletteRows 0 0x0),
    share 0xa8943924a130253259827a8591492a783148a557364850170714320 (packedPaletteRows 2 0x1b100d810),
    share 0x843617aa657592437a53834086516847768923259a7382101021a40 (packedPaletteRows 0 0x0),
    share 0x743413a956a2946892785640733187a57568a925839582101061240 (packedPaletteRows 0 0x0),
    share 0x62330a49598647348a28a045375798315a7294578a6471201165230 (packedPaletteRows 0 0x0),
    share 0x376213856795824a8398a64037a79546237458497a55412010a1260 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    share 0x9137498a532286a7347297963a63456205872a416956a0141501230 (packedPaletteRows 1 0xb880),
    share 0x35952486a85164797a37890354764a4a61934219736861202302150 (packedPaletteRows 2 0x2b100f810),
    share 0x5678179952980141623a85364943654825a7934a867632130047210 (packedPaletteRows 1 0x15810),
    share 0x524376a9887043312954963817364518654784a2795970120516230 (packedPaletteRows 1 0xd880),
    share 0xa7385394a586170272a63867914265164a87695478a982130014320 (packedPaletteRows 0 0x0),
    share 0x3434218756897a6a1538567039938575a986726a914581202062130 (packedPaletteRows 0 0x0),
    share 0x373904a066a543a48797924685687958726a859327a981201152340 (packedPaletteRows 0 0x0),
    share 0x3852132764a5384896a7a940626a499574386487513a61201097520 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 1,
    share 0xa7879a2830669485534145a65276915810742594a73941032312860 (packedPaletteRows 0 0x0),
    share 0x3285174a2936a47a3965867496735870185a89a2751641029501230 (packedPaletteRows 0 0x0),
    share 0x572164a17893a2268493506a78493592a7518a52679643108051230 (packedPaletteRows 1 0x15880),
    share 0x3242346a951a07a718478129768a29657921692784a981580056430 (packedPaletteRows 0 0x0),
    share 0x024574395580965a96167342643a8773184931247a9981820623150 (packedPaletteRows 0 0x0),
    share 0x4a24125633a2697598a7095292a574635748586347a481801701320 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 1,
    reject 1,
    share 0x65897a6341935a436826704551a49643927837215894a2101082360 (packedPaletteRows 1 0xf900),
    share 0x2584376853907445397248163179261326786792a83890150612540 (packedPaletteRows 1 0x15810),
    share 0x343a2948527615095836852a6793a87a169258674a9981240017430 (packedPaletteRows 0 0x0),
    share 0x62334958953427a747608a13a4786975a6819761584481202106530 (packedPaletteRows 0 0x0),
    share 0x6433056247865958a8905637379481297a357a89324981201174260 (packedPaletteRows 0 0x0),
    share 0x38a2169752469867397540385983a75a76944895216a61201045230 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x178319859701459a6a26543893672a6a297454a8769642380052130 (packedPaletteRows 1 0x15810),
    share 0x6a496737182946587a90a53634618553182749823a7a31204501260 (packedPaletteRows 0 0x0),
    share 0x525476148902a36256371a5879a6817689458a35762281430037410 (packedPaletteRows 0 0x0),
    share 0x4427a783259665284950364734819769703573952a8581081631240 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x947564a21374097a54656783a381766839246198524891250031270 (packedPaletteRows 0 0x0),
    share 0x925674a407897384563591a2a83265764a914a29718281030136750 (packedPaletteRows 0 0x0),
    share 0xa76a35957648328a4698403184396a495371931872a421202019760 (packedPaletteRows 0 0x0)],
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
    branch [
    ],
    branch [
    ],
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4164 : Classical.choose (branch_form_goal 1 5 [148, 4164]) :=
  from_hybrid_multiple_tree 1 5 [148, 4164] tree4164 (by decide +kernel)

private def tree4356 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    branch [
    share 0x518983467202674374a588390a5661a97a4895275a4643121501230 (packedPaletteRows 0 0x0),
    share 0x59a3179276a63284469a3736983a451714807629a54640125501230 (packedPaletteRows 1 0x11880),
    share 0x317549780252806448669387a5493157476938629348621015312a0 (packedPaletteRows 2 0x2b1013810),
    share 0x32a19098576254a158229734a67382a978913547635850160637120 (packedPaletteRows 0 0x0),
    share 0xa9571668628750473a573a924835a849834a6764735842101031620 (packedPaletteRows 0 0x0),
    share 0x843634a5679278a0421989a8453a52417195a857963581202013740 (packedPaletteRows 0 0x0),
    share 0xa93674348630577298a8705924658194867a32435864a1201126390 (packedPaletteRows 0 0x0),
    share 0x6236798474518634519853640749725a718963a5739581202032140 (packedPaletteRows 0 0x0),
    share 0x373464854291873791a5a2690474859a5a73265a367a61201025340 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    share 0x9718147623359820837642697a6a84349a571853964645201051320 (packedPaletteRows 1 0x15880),
    share 0x34515a7869569280843623497a864397345241735a8872101021560 (packedPaletteRows 1 0x15880),
    share 0x975a403296891a7a261a418539635435468758a9426460120385210 (packedPaletteRows 0 0x0),
    share 0xa73167484985206948778a94654563256a3781a9573962101031240 (packedPaletteRows 0 0x0),
    share 0x84356846910237a5a7943a694557a871562962a1798981230021340 (packedPaletteRows 0 0x0),
    share 0x423486863459703159775983a6759376148a9a72581581202012430 (packedPaletteRows 0 0x0),
    share 0x6436287982147549a589536407894a7a53163571698581202036140 (packedPaletteRows 0 0x0),
    share 0x394696857451a0a69735a74832317989764a6a85429471201028630 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 1,
    share 0x34178969578573044538369779a326a2816596528a1561240012470 (packedPaletteRows 0 0x0),
    share 0x821346957473827982a61794489165960437a379165640258501320 (packedPaletteRows 0 0x0),
    share 0x5293a48686379024567781a97518341725894987a25641304051230 (packedPaletteRows 0 0x0),
    share 0x6476798a21065791a363a498592143934876783a942381025502710 (packedPaletteRows 0 0x0),
    share 0x1981362445a9707432876485951a72a8769457a8639643201051320 (packedPaletteRows 0 0x0),
    share 0x532684a74259832381667405684791762a457419268981301057230 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 1,
    reject 1,
    share 0x8a63606728539a345925471678259619587a519837aa90120712360 (packedPaletteRows 2 0x131011810),
    share 0x4187636a9a36845477582903a752312475685941876892101052430 (packedPaletteRows 0 0x0),
    share 0x71368a8569645210394a4738a4853979586292637a5582101027640 (packedPaletteRows 0 0x0),
    share 0x75a4954386206541a09a73485347982097563682795971281103240 (packedPaletteRows 0 0x0),
    share 0x4135629a943687873765830a37915a7a52945279614682101045230 (packedPaletteRows 0 0x0),
    share 0x3a9589a4458137546542680764975a2376a8978132aa71201029350 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x5127239686947a418839740524567365a7984798156643102052130 (packedPaletteRows 1 0x15810),
    share 0xa259144839a807873255786464871976149a79a62539612500a1280 (packedPaletteRows 0 0x0),
    share 0x826569a73584578399432a71a437827059a169415a8781046106530 (packedPaletteRows 0 0x0),
    share 0x39626851780a739a2427619884759169825a92a8345251530076310 (packedPaletteRows 0 0x0)],
    branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x424731595973087a8525786381a674389a653659124961620041270 (packedPaletteRows 0 0x0),
    share 0xa7691043076894a567a642536954a3253917321a548051280872160 (packedPaletteRows 0 0x0),
    share 0x534a679284505a674a49387242913675239823195a6681801021540 (packedPaletteRows 0 0x0)],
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
    branch [
    ],
    branch [
    ],
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4356 : Classical.choose (branch_form_goal 1 5 [148, 4356]) :=
  from_hybrid_multiple_tree 1 5 [148, 4356] tree4356 (by decide +kernel)

private def tree4610 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    branch [
    share 0x6392866547745018579a39a734a28496753a8135a98381022102540 (packedPaletteRows 0 0x0),
    share 0x635294857620749473234896a54381957583a65a387781021106240 (packedPaletteRows 0 0x0),
    share 0x13a79669357a244328a56483099a41369748658579a642011501230 (packedPaletteRows 0 0x0),
    share 0x635a85347249864267aa4786035a7491752386837a5381021105240 (packedPaletteRows 0 0x0)],
    branch [
    share 0x1804a769435279384956a7a52908a174845629685a4863211021370 (packedPaletteRows 0 0x0),
    reject 17,
    share 0x49059173185a894a675523764854a7687432198a469861230023150 (packedPaletteRows 0 0x0),
    share 0x39517468082763742a945062a8a87987903456a9457642131501320 (packedPaletteRows 0 0x0),
    share 0x93a57268062a94456896a8143776a55814273947189871320031260 (packedPaletteRows 0 0x0)],
    branch [
    share 0x1aa349759369870a356746423a438162605487a6258942011281530 (packedPaletteRows 0 0x0),
    share 0x43629546296a787381a74396876a5335a740295834a981021105260 (packedPaletteRows 0 0x0),
    share 0x211a62a6789a34234876942a4189258347509a87965645031501320 (packedPaletteRows 0 0x0),
    share 0x4369465892a7433857274a5963a578a526304998a13581021106270 (packedPaletteRows 0 0x0)],
    branch [
    share 0x46031869a75791685a47a64908439752725498841a2851233023160 (packedPaletteRows 0 0x0),
    share 0x255396685104a71397470a95418276790348a568954871322402310 (packedPaletteRows 0 0x0),
    share 0x2a08766918435a1457465a9245937857841296a9478851320026130 (packedPaletteRows 0 0x0),
    share 0x5a04a13252146978a798630546528768795a134968a861234073120 (packedPaletteRows 0 0x0),
    share 0x62597a91083542a845784a634a728963487195165a9851230037120 (packedPaletteRows 0 0x0)],
    branch [
    share 0xa6a960438a137239857781539263789559481a72546572010216430 (packedPaletteRows 0 0x0),
    share 0x736259359768345648186457725a898430719641679481022102350 (packedPaletteRows 0 0x0),
    share 0x73715a344589a8735456823951948a864097239672a682011201750 (packedPaletteRows 0 0x0),
    share 0x539037a66450589a442053866382510827693a6793aa41721182750 (packedPaletteRows 0 0x0)],
    branch [
    share 0x9a631589763095346a2847302945783aa4785962745572011241630 (packedPaletteRows 0 0x0),
    share 0x6342967454380a657a88a369825167a540713978195981022152460 (packedPaletteRows 0 0x0),
    share 0x6362707654a2a851435489767a9836842730953489a481021153260 (packedPaletteRows 0 0x0),
    share 0x534576926804384a2a47985653a68186a02359975a3681021137240 (packedPaletteRows 0 0x0)],
    branch [
    share 0x178386923240674365a0364a57a78139094826875a9645211501230 (packedPaletteRows 0 0x0),
    share 0x5349678491406a816a97a5344a8257a695823167289782010215640 (packedPaletteRows 0 0x0),
    share 0x93546247a0284396a9456871a781533825a9768716a7a1020195240 (packedPaletteRows 0 0x0),
    share 0x5379a881406531489749523658647aa637125975698682010237140 (packedPaletteRows 0 0x0)],
    branch [
    ],
    branch [
    ],
    branch [
    ],
    branch [
    ],
    branch [
    ],
    branch [
    ]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4610 : Classical.choose (branch_form_goal 1 5 [148, 4610]) :=
  from_hybrid_multiple_tree 1 5 [148, 4610] tree4610 (by decide +kernel)

private def tree4612 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    reject 17,
    branch [
    share 0x56638139a46507549762349a927a8441983649a21368a1720052170 (packedPaletteRows 0 0x0),
    share 0x7691231a438206859a48579674863559472a56789a1642310051230 (packedPaletteRows 0 0x0),
    share 0x45a3839232504692a6574283a86571638a42268749a681071107950 (packedPaletteRows 0 0x0)],
    branch [
    share 0x35427a9647745892435826078691a37a518459681a4381203106520 (packedPaletteRows 0 0x0),
    share 0x5a52873792086a415937504676398584327a439a678891201143250 (packedPaletteRows 0 0x0),
    share 0x35a17861345a2843a869740574359678692a5a69712982103207140 (packedPaletteRows 0 0x0),
    share 0x3698657a9247585393482a0776423a7563485a37416481201106520 (packedPaletteRows 0 0x0)],
    branch [
    share 0x246a13279a9603472866857394571a5324a83a19524a31570041260 (packedPaletteRows 0 0x0),
    share 0x3582a02a641778639547963a45796a745913a937521981020145260 (packedPaletteRows 0 0x0),
    share 0x3440725153695192896857236725487294633978614281080637150 (packedPaletteRows 0 0x0)],
    branch [
    share 0x38a2096a54203887365875644a6839a1479576412a3691920571280 (packedPaletteRows 0 0x0),
    share 0xa64281836509347968394675529a4345381663a7142a71720052190 (packedPaletteRows 0 0x0),
    share 0x53a76a92706576582849653a63847a720835a429817581041134260 (packedPaletteRows 0 0x0)],
    branch [
    share 0x1368496202957a87a23a713675941672985a286a749645310051230 (packedPaletteRows 0 0x0),
    share 0x8420a96105689371435489768237543749864168732071520932150 (packedPaletteRows 0 0x0),
    share 0x37a3420596873549649716388a9734284a717681a25641250051230 (packedPaletteRows 0 0x0)],
    branch [
    ],
    branch [
    ],
    branch [
    ],
    branch [
    ],
    branch [
    ]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4612 : Classical.choose (branch_form_goal 1 5 [148, 4612]) :=
  from_hybrid_multiple_tree 1 5 [148, 4612] tree4612 (by decide +kernel)

private def tree4640 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    branch [
    share 0x536275a69447814388760a399a81758942a652693a4481025106270 (packedPaletteRows 0 0x0),
    reject 15,
    share 0x637259a774384696520198985a62549681a7a384567381023105420 (packedPaletteRows 0 0x0),
    share 0x53409674462387a68a59745683198297516a3296581a71020185240 (packedPaletteRows 0 0x0)],
    branch [
    share 0x5354907672481aa858629a573756196470929873461681023123450 (packedPaletteRows 0 0x0),
    reject 15,
    share 0x35648729702a417a79634576a93559230864354a698461021153270 (packedPaletteRows 0 0x0),
    share 0x53804787a4219a3923650452846949756381a49756136102a195720 (packedPaletteRows 0 0x0)],
    branch [
    share 0x6347654941a06889a871523673682978a541594372aa82010217460 (packedPaletteRows 0 0x0),
    reject 15,
    share 0x76a4a439207546793082655a3928089534a735a1897751821103420 (packedPaletteRows 0 0x0),
    share 0x43768932654775686279036a4831953018a249835a1a81024129560 (packedPaletteRows 0 0x0)],
    branch [
    ],
    reject 15,
    branch [
    ],
    branch [
    ],
    branch [
    ],
    branch [
    ]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4640 : Classical.choose (branch_form_goal 1 5 [148, 4640]) :=
  from_hybrid_multiple_tree 1 5 [148, 4640] tree4640 (by decide +kernel)

private def tree4672 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    branch [
    share 0x78638451a39441327890275a79a53249a7583571864541206608120 (packedPaletteRows 0 0x0),
    reject 15,
    share 0x46872881655a9233904526a65493253a948789134a7931701207860 (packedPaletteRows 0 0x0)],
    branch [
    share 0x2531461a98a7639528a4325775493697638a3784516571020684120 (packedPaletteRows 0 0x0),
    reject 15,
    share 0x465327732465a4342619a8284a95937586213a21895581080961340 (packedPaletteRows 0 0x0)],
    branch [
    ],
    reject 15,
    branch [
    ],
    branch [
    ],
    branch [
    ]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4672 : Classical.choose (branch_form_goal 1 5 [148, 4672]) :=
  from_hybrid_multiple_tree 1 5 [148, 4672] tree4672 (by decide +kernel)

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
    share 0x9a62710248362a7947134a56a7518921478615672a9645890051230 (packedPaletteRows 0 0x0),
    reject 15,
    share 0x958aa65769514387346109832914970348a66795438461202872510 (packedPaletteRows 0 0x0)],
    branch [
    ],
    reject 15,
    branch [
    ],
    branch [
    ],
    branch [
    ]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify4736 : Classical.choose (branch_form_goal 1 5 [148, 4736]) :=
  from_hybrid_multiple_tree 1 5 [148, 4736] tree4736 (by decide +kernel)

private def tree6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6148 : Classical.choose (branch_form_goal 1 5 [148, 6148]) :=
  from_hybrid_multiple_tree 1 5 [148, 6148] tree6148 (by decide +kernel)

private def tree6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6272 : Classical.choose (branch_form_goal 1 5 [148, 6272]) :=
  from_hybrid_multiple_tree 1 5 [148, 6272] tree6272 (by decide +kernel)

private def tree6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6656 : Classical.choose (branch_form_goal 1 5 [148, 6656]) :=
  from_hybrid_multiple_tree 1 5 [148, 6656] tree6656 (by decide +kernel)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1_H1_R1.H4 := by
  apply (Classical.choose_spec (cover_form_goal 1 5 [148] [4164, 4356, 4610, 4612, 4640, 4672, 4736, 6148, 6272, 6656])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 1 5 [148, 4164])).mp certify4164 ht
  · exact (Classical.choose_spec (branch_form_goal 1 5 [148, 4356])).mp certify4356 ht
  · exact (Classical.choose_spec (branch_form_goal 1 5 [148, 4610])).mp certify4610 ht
  · exact (Classical.choose_spec (branch_form_goal 1 5 [148, 4612])).mp certify4612 ht
  · exact (Classical.choose_spec (branch_form_goal 1 5 [148, 4640])).mp certify4640 ht
  · exact (Classical.choose_spec (branch_form_goal 1 5 [148, 4672])).mp certify4672 ht
  · exact (Classical.choose_spec (branch_form_goal 1 5 [148, 4736])).mp certify4736 ht
  · exact (Classical.choose_spec (branch_form_goal 1 5 [148, 6148])).mp certify6148 ht
  · exact (Classical.choose_spec (branch_form_goal 1 5 [148, 6272])).mp certify6272 ht
  · exact (Classical.choose_spec (branch_form_goal 1 5 [148, 6656])).mp certify6656 ht
