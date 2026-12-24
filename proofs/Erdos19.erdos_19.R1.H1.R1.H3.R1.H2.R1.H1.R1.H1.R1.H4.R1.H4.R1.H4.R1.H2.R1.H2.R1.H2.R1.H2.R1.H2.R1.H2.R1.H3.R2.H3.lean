import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R2

/-! Verify a bounded group of two-intersection outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree

namespace E19OutsideTailCombined0

private def H1 : Prop := Classical.choose (cover_goal 6 [] [672])
private def H2 : Prop := Classical.choose (cover_goal 6 [] [2084])
private def H3 : Prop := Classical.choose (cover_goal 6 [] [2068])
private def H4 : Prop := Classical.choose (cover_goal 6 [] [2208])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R2.H3 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_goal 6 [] [672, 2068, 2084, 2208])).mpr
  intro m hm ht
  have hparts : ([672, 2068, 2084, 2208] : List Nat).all (fun m => ([672] ++ [2084] ++ [2068] ++ [2208]).contains m) = true := by decide +kernel
  have hx := List.contains_iff_mem.mp (List.all_eq_true.mp hparts m hm)
  simp only [List.mem_append, or_assoc] at hx
  rcases hx with h1m | h2m | h3m | h4m
  · exact (Classical.choose_spec (cover_goal 6 [] [672])).mp h1 m h1m ht
  · exact (Classical.choose_spec (cover_goal 6 [] [2084])).mp h2 m h2m ht
  · exact (Classical.choose_spec (cover_goal 6 [] [2068])).mp h3 m h3m ht
  · exact (Classical.choose_spec (cover_goal 6 [] [2208])).mp h4 m h4m ht

end E19OutsideTailCombined0

namespace E19OutsideTailCombined1

/- Verify a bounded group of two-intersection outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_tree)

private def treecertify672_832_1216 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    reject 5,
    reject 5,
    reject 5,
    reject 5,
    branch [
    color 0x16649a5243852095876518a623a5648093a16594a914923801320,
    color 0x47642a19739a8253647a79823359876041a73849861601234a120,
    reject 95,
    reject 5,
    reject 5,
    reject 31,
    reject 31,
    reject 5,
    reject 5,
    reject 15,
    reject 15,
    reject 9,
    reject 9,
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
    reject 0],
    share 0x9876396155347212085976754218a54876093976854641423109320 [(2336, 10), (3104, 2), (3328, 10), (4132, 10), (4164, 10), (4228, 10), (4356, 3), (4612, 10), (4624, 8), (5124, 10)],
    branch [
    color 0x821a78a69a54927930a97285630867954351a4784761102653120,
    color 0x5416a3698528960549a3a84264a9203859418a533721103254160,
    color 0x23569684156943407a579312a7a40369553a69714721072153620,
    reject 15,
    reject 15,
    color 0x371826a59015a6874928639276749a30595678a34328103a56120,
    reject 0,
    color 0x2861943834947a04678751968358067946782a9376121209a3210,
    color 0x921a87378664a24570698692a757069a4a5148934951142850120,
    color 0x7889472145a5834a97095a38736708954143a7989a21012354120,
    color 0x755a82484930aa7239186823a176857049715a849421304172530,
    color 0x32531955769a847a30686a4924076985361485796821120973120,
    color 0xa869492735840916435873859a1578604258416a4a12023169230,
    color 0x6378921687390273a94864527459876031579a869a51012435120,
    color 0xa96356827409a24756872948551749a03598614337263018a9120,
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    color 0x8a5963469405264a173a8352637689504195a3781a21012348920],
    reject 95,
    branch [
    color 0x98166a44824a1763049295a78308796541593a78a521520783120,
    reject 37,
    color 0xa65470912148a2645979a8246619a480558976a34827810765120,
    reject 15,
    reject 15,
    reject 15,
    color 0x61884a59631248975a0a65327350a74681a48653a321032468120,
    reject 0,
    reject 0,
    reject 0,
    color 0x39a218a658a593842074679a247908653183764a5791251043120,
    color 0xa185283493a94426758a02a938753089479654136317012475120,
    color 0x9835830a5612747869564931823719a055642a93a916420153280,
    reject 38,
    reject 38,
    color 0x9758607483a623a15948251363579680443796184921240135720,
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    color 0x96378a3a620948562a36957844789650334a96877811421039120],
    reject 95,
    reject 37,
    reject 37,
    reject 37,
    reject 37,
    branch [
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 16,
    reject 16,
    reject 16,
    reject 16,
    color 0x526436338518497a368a195a9756248032389546841201a956210,
    reject 37],
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    reject 37,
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
private theorem certify672_832_1216 : Classical.choose (branch_goal 4 [672, 832, 1216]) :=
  from_hybrid_tree 4 [672, 832, 1216] treecertify672_832_1216 (by decide +kernel)

private def treecertify672_832_2068 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    branch [
    color 0x985a478a12342098765542197630597a868a3514a594132108320,
    color 0x8672491a527130859764a7389a746890569871549a36132104230,
    reject 37,
    color 0x79a746a1263a68384950756378108567445781969824123105230,
    reject 95,
    color 0x97a482a1647934358976085139a076854297451a652a132108230,
    reject 95,
    reject 37,
    reject 37,
    reject 37,
    reject 37,
    color 0x83a64a465950259806a146a8994327a8575183241732101254360,
    color 0x636941784a254685473907834590a968293861721752101253640,
    reject 95,
    color 0x32a415897267a99057a6379635260785467a5148a914231420130,
    reject 95,
    color 0x57429659627337642a08274964015a79345871298213808314560,
    color 0x4679834a5921294a50765721a308579645a41386a576123104320,
    reject 37,
    reject 37],
    reject 5,
    branch [
    color 0x6762519a31842aa0268948a95717806549471a858932130546320,
    reject 95,
    color 0x545647a3960785739048621384aa3857687a65212711220613540,
    reject 95,
    color 0x45486395a892643807645a69832075684682459a97112132a0130,
    reject 95,
    color 0x8a5537654339468a057926415903482a717836421772101428350,
    color 0x73958964239a438a5036938927667508456218746811240275130,
    reject 95,
    color 0x165a396aa34236780595a7814702548a628659148728103916230,
    color 0x96a476387524564093a17372584a5068963879a52711202513640,
    reject 95,
    color 0x5428535946a089948763073a25660875482619456713217042130,
    reject 95,
    color 0x59256864a94a62a40895187263960578484936159813132015320,
    color 0x86a36574964750a47385789136759820419548621732101425630,
    color 0x3836534a91a59470a38a16873286905747a428165412124076230],
    reject 5,
    reject 31,
    reject 5,
    branch [
    color 0xa35416292459a8745897086317507568469752144932103186230,
    color 0x175a85a3898276420765892154754960831796547923130641320,
    color 0xa8453942976478830674a56783107568428149656a12123105230,
    color 0x731871a298a4756489560a651390786542a689744932123501230,
    color 0xa2684943175387410756867394584570a78a21641832120569230,
    color 0x9a452397416a386a50697167829876504539a7188a23182015320,
    color 0x4a54396a221651506a48387635a685074a4256897932109184230,
    color 0x25478971380673863597036159857086418a25949542121064230,
    color 0x9a4553778292043579608398a67a0724562a8154471913180a230],
    reject 95,
    reject 5,
    reject 5,
    reject 31,
    reject 31,
    branch [
    reject 5,
    reject 5,
    color 0x691a428a7853a5807297689a13076598415936a49674132410320,
    color 0x9538922864673a7690a58143679067845a6592145823115740230,
    reject 95,
    color 0x995a75402443166304987a39158807654842a7955a23112780230,
    reject 95,
    color 0x77689681395235809673517866297058482a67949442143051230,
    reject 37],
    reject 5,
    reject 5,
    reject 5,
    branch [
    color 0x855406271398a9438750651a942a6458717836548a23120617320,
    color 0x351a892a842595a6798301834767460855921a746842163071230,
    reject 5,
    reject 31,
    reject 5],
    reject 95,
    branch [
    ],
    reject 95,
    branch [
    ],
    reject 5,
    reject 31,
    reject 5]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_832_2068 : Classical.choose (branch_goal 4 [672, 832, 2068]) :=
  from_hybrid_tree 4 [672, 832, 2068] treecertify672_832_2068 (by decide +kernel)

private def treecertify672_832_2084_2128 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    color 0x4a5942369a85170436aa76489169a078571853695612302374120,
    reject 101,
    reject 0,
    color 0x351264178448a6a0856a58174824950769a73684a921330725310,
    reject 101,
    color 0x3a5169164a75768254780263a95075864824761a8513203924130,
    color 0x28947a3748a9a586340162a37308567949a684374912112706820,
    color 0x685425175a74997630a23a685307689543179564a612102943120,
    reject 101,
    reject 101,
    reject 101,
    color 0x136a5864589a7a457029665732806873a471263a3741231205490,
    reject 101,
    color 0x6355a389a204987a598642a938586570496415a27813210426130,
    reject 101,
    color 0x7658a47682596a01729689a7339750864a925678491420423a510,
    reject 101,
    color 0x423a27a4906803598242793515643920a3856a977911765043610,
    reject 101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_832_2084_2128 : Classical.choose (branch_goal 3 [672, 832, 2084, 2128]) :=
  from_hybrid_tree 3 [672, 832, 2084, 2128] treecertify672_832_2084_2128 (by decide +kernel)

private def treecertify672_832_2084_2192 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    color 0x945247a48550818a56757381a3a89670416a79347623102314250,
    reject 127,
    reject 0,
    color 0x8537a432a4a964568051a9827504897a375248699813210273410,
    color 0x297894a46639648309587836a4170386556127348311225170290,
    color 0x86693a45a5762970768219485930874561a58364a812123510320,
    reject 127,
    color 0xa916273127859920a346587933075986449631754358142806120,
    reject 127,
    reject 127,
    reject 127,
    color 0x3439a8856924a74409658943a71a5307817268531821610673240,
    reject 127,
    color 0x8458406a3197a3724a9856132597580647824a615a13260214730,
    reject 127,
    color 0x754452748a600358679a7863568a7520493a8564a611312034210,
    color 0x4764786754593269580521938304957a625689478913201326410,
    reject 127,
    reject 127]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_832_2084_2192 : Classical.choose (branch_goal 3 [672, 832, 2084, 2192]) :=
  from_hybrid_tree 3 [672, 832, 2084, 2192] treecertify672_832_2084_2192 (by decide +kernel)

private def treecertify672_832_2084_2240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    color 0x5324129a677868103a948961a4068795367a5234a678251904210,
    color 0x266748a31759635140a17a86440957863a5364878a85221403210,
    color 0x245a45941a87958307a8917233078a4959a758427613201325410,
    color 0x1695384682a24079a859274569a3450685a81943a532110463120,
    reject 0,
    color 0x2358471788a73a5960491862a307596844a95762a411204625710,
    color 0x79a68165a56039a2574688359a238970617468533813421407120,
    color 0x52143678316988a79034926874085796383496519325102614520,
    color 0x36877850284935a29047873259aa094681648573a913512460120,
    color 0x56a523847a83a720934125a973076985473456984a12116970620,
    color 0x7324948960a179785a324296573576804a1574964a11230625130,
    color 0x4a6932957136940869791876a23a6805482714535612150748290,
    color 0xa48963573109a245678529a8448719a0695a84637822501649120,
    color 0x753376199452a240956873725a98035a615976436942110a43120,
    color 0x236a4810599a756973845381685264a07782a6516742103154230,
    color 0x84a7168092394a9358467a236786578044895162641320172a130,
    color 0x9855a27526a703978043a149594780356823659a3411243098210,
    color 0x9a46a4462088357914a2578a937659804a9356427817210325610,
    color 0x663781a99308a472695a8947615968a038a576134921442038120,
    color 0x3769583a6275469380a4265788750642a582a6472712113045130,
    color 0x2784576a459269451086a8243386045a949a87638513720361720]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_832_2084_2240 : Classical.choose (branch_goal 3 [672, 832, 2084, 2240]) :=
  from_hybrid_tree 3 [672, 832, 2084, 2240] treecertify672_832_2084_2240 (by decide +kernel)

private def treecertify672_832_2084_2320 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    color 0x5196a9818437440756835871aa807359498267537521632609210,
    reject 133,
    reject 0,
    color 0x788a23391a79457432069a82440785693a4573986416216208710,
    color 0x74a882378516534409576946187a6708367a49836a21932590210,
    color 0x1a6798a3986154774032a36583096578438174a97625102549120,
    reject 133,
    reject 133,
    color 0x53369258471a6a08695973a6874a0983162831976721250143250,
    reject 133,
    color 0x739661408529a48571054a679547936a89a783566732102154320,
    color 0x436a964585129062840a7a5293878a6946a489535731201234610,
    reject 133,
    color 0x953462a7a7537033a098438761578506426549a79511221406230,
    reject 133,
    color 0xa5684698a431690328a512a98398706546a952344811204235610,
    color 0x967752645958a42a70671983430285a96a9638218213140317540,
    reject 133,
    reject 133]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_832_2084_2320 : Classical.choose (branch_goal 3 [672, 832, 2084, 2320]) :=
  from_hybrid_tree 3 [672, 832, 2084, 2320] treecertify672_832_2084_2320 (by decide +kernel)

private def treecertify672_832_2084_2576 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    color 0x621533498a97aa548708795635087649a25879467613201425130,
    color 0xa869217a84307238a6457462a4695807316a53899375112405120,
    color 0x14985a3406a742684594a6985598a2703325198a7623110532140,
    reject 0,
    color 0x1a7573a86945398064776a523625970848241a758523110426130,
    color 0x37524a79852aa16698403571369087654429185a9a11230657230,
    color 0x5867962a74233a2934014a8794095687341895769712105316520,
    color 0x5a926489398a67381904a3a16280856746185792a413204271530,
    color 0xa86891a9915476a05783a758134508a6929376545413220763210,
    color 0x853a2164835982a70962549674096875361975a86a14102754120,
    color 0x295848453a12687a7308937619a086754a2574164711203695230,
    color 0x9465838a8a61519075851a297a257906838257644912330762310,
    color 0x6a15958249837943078176923309875645846a917422104316520,
    color 0x13750a8549279828964056582377965a4a6498375732110436120,
    color 0x664a57903782598832497293816876504429561a9811203714530,
    color 0x66a9338a54297927068475183809427565287a649513114860230,
    color 0x379505698a4144a732862185a3896705428a4956a711230526910,
    color 0x432a643875590a74023217a38654370893a564717816182016520,
    color 0x48438768727903529063918a5a637098426a3184921a154063750,
    color 0x77938423076285a62978a795349831a02592a8438211540351470]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_832_2084_2576 : Classical.choose (branch_goal 3 [672, 832, 2084, 2576]) :=
  from_hybrid_tree 3 [672, 832, 2084, 2576] treecertify672_832_2084_2576 (by decide +kernel)

private def treecertify672_832_2084_3088 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    reject 0,
    color 0x9624753841a62787650a427967019648535a9714a621330815320,
    color 0x5376a2169487843485069697351360a787485a637921512a40210,
    color 0x436a4683753678978059475265083974a19548366712102514320,
    color 0x25613a58945670937692a93471638570a6a738546741201423510,
    color 0xa49648a6857995a80674a2516792140583758a242812330174360,
    color 0x424137685690439502a23859753a9487697a34566771201523410,
    color 0x83a95182a24396076390a38a791790586978a6254521415068210,
    color 0x616545479316798508aa978238076a4955a937614732102315620,
    color 0x685677409325826897a529317397a8406a4568935741201326410,
    color 0x9a5248454527270678a043579616a03588462159a611996018270,
    color 0x36a57930142648384796518977a865304534786a6721201425310,
    color 0x5645761a2a49a699407353a256776058453a47167412312930120,
    color 0x7215694049a2435078676a319a407569838267545721331980210,
    color 0x961395475870867539a42a6138637a405a8693523721201526810,
    color 0x762395941830a1a8734715a2884570693a8437654762102315620,
    color 0x16524893768965a0713183952637a509469738543742120514620]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_832_2084_3088 : Classical.choose (branch_goal 3 [672, 832, 2084, 3088]) :=
  from_hybrid_tree 3 [672, 832, 2084, 3088] treecertify672_832_2084_3088 (by decide +kernel)

private def treecertify672_832_2084_3136 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    reject 0,
    color 0x786a3945028a745789629437696517408825694a6731201425130,
    color 0x63478a57901309a562487496a751758037a91543894261203a120,
    color 0x9435a726353494096781639456820435761487238712180516290,
    color 0x754a83a9478013946285768723a576804815624a9711203246130,
    color 0x543a96797468340859747156a8794a06325768439611220a85210,
    color 0x6a83694041a8a46259759738697156a04a5196835912342380120,
    color 0x356982849079063a14758697135576804286a7198711223056230,
    color 0x453877a58463540967868a9142904835787215939512162130260,
    color 0x2a656547788439280a557462a1047936848139676731201324150,
    color 0xa51375818939a246a5078372a4608739551946739a62102865120,
    color 0x778a99845a683456089a87514a052647919476a34912102617280,
    color 0x5aa794673a60828a4539159281776580431496577512302814620,
    color 0x7945aa8435850a489033a21875983067485937a69312112074520,
    color 0x76390639a4a8a6542797a68541a987603581a9639821521350120,
    color 0x6a48a33670925931a788924a55716980357389648912402451620,
    color 0x486798365039a6742587594a2159834064a1576364217013a9120]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_832_2084_3136 : Classical.choose (branch_goal 3 [672, 832, 2084, 3136]) :=
  from_hybrid_tree 3 [672, 832, 2084, 3136] treecertify672_832_2084_3136 (by decide +kernel)

private def treecertify672_832_2084_3200 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    reject 0,
    color 0x526956a4329a84837067814a3309487a535268496711207435210,
    color 0x7159314a613a624560987974a320473a649a6753a752120354120,
    color 0x5362347793a394670987951646047825382154634812180165290,
    color 0xa1a59846157322457690892487a0978a57814a5383321306a9120,
    color 0x893450783437a468759978a1425497a034a196235712125130280,
    color 0xa39736705898a274956352a4719a5380658a4913952141048a120,
    color 0x24656974536438379a520314895056847a3746815711207821690,
    color 0x3935424a896574087696195747943605826a4583a611220783210,
    color 0x67563a24899430a285754963a9a8501674182a595711203246130,
    color 0x46a589249a361637240592a97350357a859731a85711204328140,
    color 0xa62365743930157862945a2186945a807537864a8711207245310,
    color 0x1998146309537249708567a65423567a968471937a82120538120,
    color 0x78876a34704836a975049216525309a4734a89729a12116042360,
    color 0x285383740a29a6547285378944376580a49a16738712910a93120,
    color 0x5897643068029571a8441897587a3690239215767a12143052340,
    color 0xa67589707846a5139404891654670832a34a71683412153062750]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_832_2084_3200 : Classical.choose (branch_goal 3 [672, 832, 2084, 3200]) :=
  from_hybrid_tree 3 [672, 832, 2084, 3200] treecertify672_832_2084_3200 (by decide +kernel)

private def treecertify672_832_2084_3328 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    reject 0,
    color 0x96552387451369084632179683698507443978528611224709510,
    color 0x95928408477a43764a59116723557860471695824513203216830,
    color 0x869457263036045786994a875273549064869523a511821034210,
    color 0x7562404a2989a98174635518a67687504891274aa713203451230,
    color 0x256a3a6a143844087597419867493806a67829a39819220367210,
    color 0x395a6a46408538649179857368539470a726583a6721201435210,
    color 0x649871a6801509a478526a3465936a70875649837852412093120,
    color 0x461362a38151347950868a9747058a46394685a38a15220346210,
    color 0x4a1981253707a569248628a95389a5107a476893891240374a120,
    color 0x15a8675a94930246a8507893a24a4039547618a34862112096120,
    color 0x764a3895173674a302947968a8045967395a43866712102314520,
    color 0xa39196368a67024967058a587247640a949187537a52142059120,
    color 0x8456a548697845394a045a37627a305693961257a612112073240,
    color 0x35a683540a59a5674287439864689130587456a37312712a09120,
    color 0xa64741525692307689a425a7897406a5389756346732110534120,
    color 0x4236a9311849a457826a824597619a80357894a36821563950120]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_832_2084_3328 : Classical.choose (branch_goal 3 [672, 832, 2084, 3328]) :=
  from_hybrid_tree 3 [672, 832, 2084, 3328] treecertify672_832_2084_3328 (by decide +kernel)

private def treecertify672_832_2084_4144 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    reject 6,
    reject 32,
    reject 96,
    reject 38,
    reject 96,
    reject 96,
    reject 96,
    reject 96,
    reject 96]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_832_2084_4144 : Classical.choose (branch_goal 3 [672, 832, 2084, 4144]) :=
  from_hybrid_tree 3 [672, 832, 2084, 4144] treecertify672_832_2084_4144 (by decide +kernel)

private def treecertify672_832_2084_4164 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    reject 6,
    reject 6,
    reject 6,
    reject 6,
    reject 6,
    reject 6,
    reject 6,
    reject 6]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_832_2084_4164 : Classical.choose (branch_goal 3 [672, 832, 2084, 4164]) :=
  from_hybrid_tree 3 [672, 832, 2084, 4164] treecertify672_832_2084_4164 (by decide +kernel)

private def treecertify672_832_2084_4176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    reject 32,
    reject 38,
    reject 102,
    reject 102,
    reject 102,
    reject 102,
    reject 102,
    reject 102]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_832_2084_4176 : Classical.choose (branch_goal 3 [672, 832, 2084, 4176]) :=
  from_hybrid_tree 3 [672, 832, 2084, 4176] treecertify672_832_2084_4176 (by decide +kernel)

private def treecertify672_832_2084_4228 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    reject 32,
    reject 32,
    reject 32,
    reject 32,
    reject 32,
    reject 32,
    reject 32]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_832_2084_4228 : Classical.choose (branch_goal 3 [672, 832, 2084, 4228]) :=
  from_hybrid_tree 3 [672, 832, 2084, 4228] treecertify672_832_2084_4228 (by decide +kernel)

private def treecertify672_832_2084_4240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    reject 38,
    reject 128,
    reject 128,
    reject 128,
    reject 128,
    reject 128,
    reject 128]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_832_2084_4240 : Classical.choose (branch_goal 3 [672, 832, 2084, 4240]) :=
  from_hybrid_tree 3 [672, 832, 2084, 4240] treecertify672_832_2084_4240 (by decide +kernel)

private def treecertify672_832_2084_4288 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  share 0xa8742a39764658839a702425968730968754184a59697110265a120 [(4612, 3), (5124, 10), (5152, 5)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_832_2084_4288 : Classical.choose (branch_goal 3 [672, 832, 2084, 4288]) :=
  from_hybrid_tree 3 [672, 832, 2084, 4288] treecertify672_832_2084_4288 (by decide +kernel)

private def treecertify672_832_2084_4356 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    reject 38,
    reject 38,
    reject 38,
    reject 38,
    reject 38]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_832_2084_4356 : Classical.choose (branch_goal 3 [672, 832, 2084, 4356]) :=
  from_hybrid_tree 3 [672, 832, 2084, 4356] treecertify672_832_2084_4356 (by decide +kernel)

private def treecertify672_832_2084_4368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    reject 134,
    reject 134,
    reject 134,
    reject 134,
    reject 134]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_832_2084_4368 : Classical.choose (branch_goal 3 [672, 832, 2084, 4368]) :=
  from_hybrid_tree 3 [672, 832, 2084, 4368] treecertify672_832_2084_4368 (by decide +kernel)

private def treecertify672_832_2084_4384 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  share 0x498678326713a09a276458593827a139760475a9863632501a59120 [(4612, 8), (5124, 1), (5184, 4)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_832_2084_4384 : Classical.choose (branch_goal 3 [672, 832, 2084, 4384]) :=
  from_hybrid_tree 3 [672, 832, 2084, 4384] treecertify672_832_2084_4384 (by decide +kernel)

private def treecertify672_832_2084_4612 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  share 0x16aa58392523897224097568529a739370a8a54196383611046a120 [(5152, 7)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_832_2084_4612 : Classical.choose (branch_goal 3 [672, 832, 2084, 4612]) :=
  from_hybrid_tree 3 [672, 832, 2084, 4612] treecertify672_832_2084_4612 (by decide +kernel)

private def treecertify672_832_2084_4624 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  share 0x57a4598326945962438017a16725309768541539786762104813920 []

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_832_2084_4624 : Classical.choose (branch_goal 3 [672, 832, 2084, 4624]) :=
  from_hybrid_tree 3 [672, 832, 2084, 4624] treecertify672_832_2084_4624 (by decide +kernel)

private def treecertify672_832_2084_5124 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_832_2084_5124 : Classical.choose (branch_goal 3 [672, 832, 2084, 5124]) :=
  from_hybrid_tree 3 [672, 832, 2084, 5124] treecertify672_832_2084_5124 (by decide +kernel)

private def treecertify672_832_2084_5136 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_832_2084_5136 : Classical.choose (branch_goal 3 [672, 832, 2084, 5136]) :=
  from_hybrid_tree 3 [672, 832, 2084, 5136] treecertify672_832_2084_5136 (by decide +kernel)

private def treecertify672_832_2084_5152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_832_2084_5152 : Classical.choose (branch_goal 3 [672, 832, 2084, 5152]) :=
  from_hybrid_tree 3 [672, 832, 2084, 5152] treecertify672_832_2084_5152 (by decide +kernel)

private def treecertify672_832_2084_5184 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_832_2084_5184 : Classical.choose (branch_goal 3 [672, 832, 2084, 5184]) :=
  from_hybrid_tree 3 [672, 832, 2084, 5184] treecertify672_832_2084_5184 (by decide +kernel)

private def treecertify672_832_2084_5248 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_832_2084_5248 : Classical.choose (branch_goal 3 [672, 832, 2084, 5248]) :=
  from_hybrid_tree 3 [672, 832, 2084, 5248] treecertify672_832_2084_5248 (by decide +kernel)

private def treecertify672_832_2084_5376 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_832_2084_5376 : Classical.choose (branch_goal 3 [672, 832, 2084, 5376]) :=
  from_hybrid_tree 3 [672, 832, 2084, 5376] treecertify672_832_2084_5376 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_832_2084 : Classical.choose (branch_goal 4 [672, 832, 2084]) := by
  apply from_cover_goal 3 [672, 832, 2084] [2128, 2192, 2240, 2320, 2576, 3088, 3136, 3200, 3328, 4144, 4164, 4176, 4228, 4240, 4288, 4356, 4368, 4384, 4612, 4624, 5124, 5136, 5152, 5184, 5248, 5376] [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  · decide +kernel
  · apply (Classical.choose_spec (cover_goal 3 [672, 832, 2084] [2128, 2192, 2240, 2320, 2576, 3088, 3136, 3200, 3328, 4144, 4164, 4176, 4228, 4240, 4288, 4356, 4368, 4384, 4612, 4624, 5124, 5136, 5152, 5184, 5248, 5376])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_goal 3 [672, 832, 2084, 2128])).mp certify672_832_2084_2128 ht
    · exact (Classical.choose_spec (branch_goal 3 [672, 832, 2084, 2192])).mp certify672_832_2084_2192 ht
    · exact (Classical.choose_spec (branch_goal 3 [672, 832, 2084, 2240])).mp certify672_832_2084_2240 ht
    · exact (Classical.choose_spec (branch_goal 3 [672, 832, 2084, 2320])).mp certify672_832_2084_2320 ht
    · exact (Classical.choose_spec (branch_goal 3 [672, 832, 2084, 2576])).mp certify672_832_2084_2576 ht
    · exact (Classical.choose_spec (branch_goal 3 [672, 832, 2084, 3088])).mp certify672_832_2084_3088 ht
    · exact (Classical.choose_spec (branch_goal 3 [672, 832, 2084, 3136])).mp certify672_832_2084_3136 ht
    · exact (Classical.choose_spec (branch_goal 3 [672, 832, 2084, 3200])).mp certify672_832_2084_3200 ht
    · exact (Classical.choose_spec (branch_goal 3 [672, 832, 2084, 3328])).mp certify672_832_2084_3328 ht
    · exact (Classical.choose_spec (branch_goal 3 [672, 832, 2084, 4144])).mp certify672_832_2084_4144 ht
    · exact (Classical.choose_spec (branch_goal 3 [672, 832, 2084, 4164])).mp certify672_832_2084_4164 ht
    · exact (Classical.choose_spec (branch_goal 3 [672, 832, 2084, 4176])).mp certify672_832_2084_4176 ht
    · exact (Classical.choose_spec (branch_goal 3 [672, 832, 2084, 4228])).mp certify672_832_2084_4228 ht
    · exact (Classical.choose_spec (branch_goal 3 [672, 832, 2084, 4240])).mp certify672_832_2084_4240 ht
    · exact (Classical.choose_spec (branch_goal 3 [672, 832, 2084, 4288])).mp certify672_832_2084_4288 ht
    · exact (Classical.choose_spec (branch_goal 3 [672, 832, 2084, 4356])).mp certify672_832_2084_4356 ht
    · exact (Classical.choose_spec (branch_goal 3 [672, 832, 2084, 4368])).mp certify672_832_2084_4368 ht
    · exact (Classical.choose_spec (branch_goal 3 [672, 832, 2084, 4384])).mp certify672_832_2084_4384 ht
    · exact (Classical.choose_spec (branch_goal 3 [672, 832, 2084, 4612])).mp certify672_832_2084_4612 ht
    · exact (Classical.choose_spec (branch_goal 3 [672, 832, 2084, 4624])).mp certify672_832_2084_4624 ht
    · exact (Classical.choose_spec (branch_goal 3 [672, 832, 2084, 5124])).mp certify672_832_2084_5124 ht
    · exact (Classical.choose_spec (branch_goal 3 [672, 832, 2084, 5136])).mp certify672_832_2084_5136 ht
    · exact (Classical.choose_spec (branch_goal 3 [672, 832, 2084, 5152])).mp certify672_832_2084_5152 ht
    · exact (Classical.choose_spec (branch_goal 3 [672, 832, 2084, 5184])).mp certify672_832_2084_5184 ht
    · exact (Classical.choose_spec (branch_goal 3 [672, 832, 2084, 5248])).mp certify672_832_2084_5248 ht
    · exact (Classical.choose_spec (branch_goal 3 [672, 832, 2084, 5376])).mp certify672_832_2084_5376 ht

private def treecertify672_832_2240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    reject 5,
    reject 5,
    branch [
    color 0xa55203194187a2968543a542669753a086849a5346437127a0120,
    reject 95,
    color 0x29414a0856347a8963287256a356879049a841755815201634120,
    reject 95,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 5,
    reject 5,
    color 0x49596517362387624a052798a4087695387a61498311248a05120,
    reject 95,
    color 0x927847567369526741081294549530786359184a4811238069320,
    reject 95,
    color 0x435a71540628a9735a842579a14567803378a194582192093a120,
    reject 5,
    reject 31,
    reject 5],
    branch [
    color 0x8545a921769373907855614982098546797653247813621430210,
    color 0xa545117309a245a06873682748675439a849a6137a21920935120,
    reject 37,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 6,
    reject 6,
    color 0xa33184556709a28574642637971389a0595761436526201793120,
    color 0x5a3644176839240789629538717a9305484975139728215304120,
    color 0x47890495a316226794a382a576968750436719a59a13210534120,
    color 0x2476037a98951495876a1368426894a05459a6239a13120843210,
    color 0xa73795864922573a6106259a340635a9736479588311204517420,
    color 0x38957457642a4870691a568796039a85269873a25711243210340,
    reject 37,
    reject 37],
    reject 95,
    branch [
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 6,
    reject 6,
    color 0x39545471864a30285692369a75a90734898163a78721201635120,
    color 0x26953591864a7736420584783a24a7095781465a4731201563120,
    color 0xa558283267a549430729a72513967805484951364611406719820,
    color 0x4678486539781a5930251629339078564983a7642312120754810,
    color 0x3574816a06a9a562748429a538954370694687534821210a39120,
    color 0x8618653a5809a75268454789337a951061a574636324132047120,
    reject 37,
    reject 37],
    reject 95,
    branch [
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 6,
    reject 6,
    color 0x2732930a54968372575a9468a14567903316597a5614102a43120,
    color 0xa78316920759a48257682946a4367a8056a7851348121405a9120,
    reject 95,
    color 0x7381a50a592284a937529786a4659870395371464516201863120,
    reject 95,
    color 0x2668430a19a54268793a824497831a506619a7838312409a56120,
    color 0x4184a2053695a14389857169a4628570382639a7a712670394210,
    color 0x63a795636475806a981953a25a97108343a429718912420431260],
    reject 37,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 6,
    reject 6,
    branch [
    reject 6,
    reject 6,
    reject 6,
    reject 6,
    reject 6,
    reject 6],
    branch [
    color 0x933455667764275049836185a8267053482734968519281093210,
    color 0x1a29640133aa82946758639a27a136905978a5439678201478120,
    color 0x6449830237aa8472695286a39193786045914a838a15201354120,
    reject 37,
    reject 37],
    reject 95,
    branch [
    ],
    reject 95,
    branch [
    ],
    branch [
    ],
    reject 37,
    reject 37]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_832_2240 : Classical.choose (branch_goal 4 [672, 832, 2240]) :=
  from_hybrid_tree 4 [672, 832, 2240] treecertify672_832_2240 (by decide +kernel)

private def treecertify672_832_2564 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    branch [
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
    color 0xa639198820496478750794a6172a5986338267a44731412603210,
    color 0x745a1799483a93856740275962105678452387498a21310425310,
    color 0x5130a568a34973950685a831648a25379a3689546821621490210,
    reject 5,
    reject 31,
    reject 5],
    branch [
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
    color 0x965a2638324a2489057538a94403819a66749a833711205416250,
    color 0x5a3098117533924796508a752848795a3981a473894212034a120,
    color 0x5a639546a5379495608871a458a0293769a418634912120681250,
    color 0x7a2819470308a594267786a426a3789056578943462141605a120,
    color 0xa4765235a3558a306744517687328069a86a24718412180731250,
    color 0x863465a806471598240467a1547082369349768aa812531057310],
    reject 5,
    reject 31,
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
    branch [
    reject 96,
    reject 96,
    reject 5,
    reject 31,
    reject 5],
    branch [
    ],
    branch [
    ],
    branch [
    ],
    reject 5,
    reject 31,
    reject 5]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_832_2564 : Classical.choose (branch_goal 4 [672, 832, 2564]) :=
  from_hybrid_tree 4 [672, 832, 2564] treecertify672_832_2564 (by decide +kernel)

private def treecertify672_832_3076 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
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
    branch [
    ],
    branch [
    ],
    reject 5,
    reject 31,
    reject 5]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_832_3076 : Classical.choose (branch_goal 4 [672, 832, 3076]) :=
  from_hybrid_tree 4 [672, 832, 3076] treecertify672_832_3076 (by decide +kernel)

private def treecertify672_832_3104 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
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
    branch [
    ],
    branch [
    ],
    branch [
    ]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_832_3104 : Classical.choose (branch_goal 4 [672, 832, 3104]) :=
  from_hybrid_tree 4 [672, 832, 3104] treecertify672_832_3104 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_832 : Classical.choose (branch_goal 5 [672, 832]) := by
  apply from_cover_goal 4 [672, 832] [1216, 2068, 2084, 2240, 2564, 3076, 3104] [8, 8, 8, 8, 8, 8, 8, 6, 6, 6, 6, 8, 8, 8, 8, 0, 6, 6, 6, 6, 6, 0, 0, 96, 6, 6, 32, 32, 0, 6, 6, 6, 0, 96, 0, 96, 0, 6, 32, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  · decide +kernel
  · apply (Classical.choose_spec (cover_goal 4 [672, 832] [1216, 2068, 2084, 2240, 2564, 3076, 3104])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_goal 4 [672, 832, 1216])).mp certify672_832_1216 ht
    · exact (Classical.choose_spec (branch_goal 4 [672, 832, 2068])).mp certify672_832_2068 ht
    · exact (Classical.choose_spec (branch_goal 4 [672, 832, 2084])).mp certify672_832_2084 ht
    · exact (Classical.choose_spec (branch_goal 4 [672, 832, 2240])).mp certify672_832_2240 ht
    · exact (Classical.choose_spec (branch_goal 4 [672, 832, 2564])).mp certify672_832_2564 ht
    · exact (Classical.choose_spec (branch_goal 4 [672, 832, 3076])).mp certify672_832_3076 ht
    · exact (Classical.choose_spec (branch_goal 4 [672, 832, 3104])).mp certify672_832_3104 ht

private def treecertify672_1344 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    branch [
    branch [
    color 0x3678698a93102507689754168a845306996871545a35122107320,
    color 0x1893a4657569573094a9a851325867904a1567484a43122018230,
    reject 45,
    color 0x91897a426a17a93508a7475289606578447152894814233205130,
    reject 95,
    color 0x894a748640a5213056897695a18a6290452a18649852133104230,
    reject 95,
    reject 45,
    reject 45,
    reject 45,
    reject 45,
    color 0x23345a7a966886975425821796753984a974813a4712100165320,
    color 0xa944876425532137a09645963a705876412974a58711230629130,
    reject 95,
    color 0x85498a144a723075896964a71a2967058a8751947652133108230,
    color 0x345669a9736525803747a9148406785a2172569a8712180241630,
    reject 45,
    reject 45,
    reject 45,
    reject 45],
    reject 13,
    reject 15,
    reject 31,
    reject 13,
    reject 13,
    branch [
    color 0x198a931a2379665aa50976371580657848265a944532120781230,
    color 0x9368493a012744267506812795a50a89469173548623181450320,
    color 0x4682a47a93580538497063615875068747a846156712123104230,
    color 0x967472623a3959018046a7359165687042a618498a32148107230,
    reject 15,
    reject 15,
    color 0xa9527626724a803687059175a867a680956819248415133091230,
    reject 15,
    reject 15],
    reject 95,
    reject 13,
    reject 13,
    reject 31,
    reject 31,
    branch [
    reject 13,
    reject 13,
    color 0xa87950354874204697875189a93a706549387a155a31122140320,
    reject 15,
    reject 15,
    color 0x497a524a58163589760a519876795a02481762a4a621133049230,
    reject 29,
    reject 29,
    reject 45],
    reject 13,
    reject 13,
    reject 13,
    reject 15,
    reject 15,
    reject 15,
    reject 31,
    reject 13,
    reject 13,
    reject 13,
    reject 13],
    branch [
    branch [
    color 0x4a5918768325330786923754873a49056815a9648462114907120,
    reject 15,
    reject 0,
    color 0x6a532898944a29557067863519061578a82a1974a531230176230,
    reject 109,
    color 0x7496387902a758a490586389257650874512469a8713213260130,
    color 0x2554136698933756849a798166827a5033a85721477210012a590,
    color 0xa59423a6435674971a02697a33706895435497a67912102154820,
    reject 109,
    reject 109,
    reject 109,
    reject 15,
    reject 15,
    reject 15,
    color 0xa45663517a52793a1486241932765940a98a75464732100126530,
    reject 15,
    reject 15,
    reject 15,
    reject 15],
    branch [
    color 0x6523465746a499a47862714a81385970685a39127631200125340,
    reject 127,
    reject 0,
    color 0x2458691a13578549436a6891778a569027925a689612300372510,
    color 0x9364751576891848672a9158a27a938064a927653741200265410,
    color 0xa52a9384075659460581967a28360947571a59646912123410320,
    reject 127,
    color 0x87a54832975a2238a605218a33607985494675816a14106154720,
    reject 127,
    reject 127,
    reject 127,
    color 0x8762986258943a6a1740593a16850876465192489a13230451230,
    reject 127,
    color 0xa45934296a31a56824986172463a54809578396a4711200265310,
    reject 127,
    color 0x83a517a4894290825840a729563068574a5271494513231907130,
    reject 127,
    color 0x47a5912a6347438670995a41647086a5352638a4a811228305210,
    reject 127],
    branch [
    color 0x9713462384681365879487695517a920359376247621400253180,
    reject 15,
    color 0x381682735a4240659a878a529a64805734a718634726117530120,
    color 0x51623a97847a8356879485a63a971530212735646a21400342180,
    reject 0,
    color 0x7a945712483863074a518a523356097843587a92a811290234910,
    color 0x37a583764842a245608976293450369a7814a7937a52110956120,
    color 0x92896a21535745309488572693075896461895377627116430120,
    color 0x3883192451624245609789473850539a619864734672160753120,
    color 0x82a77a5a3220863420978429a4506987341976586815116904520,
    color 0x34a37469977832659a431a69325657804726a5985a11200126730,
    color 0xa85359638442845687968319a34a2910592a56139a12600143280,
    color 0xa54893387699a42675825763a63985a046a4985356227007a4120,
    color 0x81613275632479a25467864a893384107986a51348a250079a120,
    color 0x93886a2054a15460798a9183448039a5642958633a11223540210,
    color 0x3937588215a9a472586743952a1593708861a4735821400a43120,
    color 0x3498577369a2a673850a2619541053a972a794318716204521460,
    color 0x7a4931546283438596a472578366578046789a127611200825130,
    color 0x96a4682a3554140597831748a80437a6582a6473a811223706210,
    color 0x315a48418359a5427684298733897a40597165a37822100a39120,
    color 0x657a43623418a542976789a4218967a0316845a34321500a58120],
    branch [
    reject 15,
    reject 141,
    reject 0,
    color 0x6a974a837168a96804213269a306857943572486a551251203710,
    color 0x7598348a24294975406383761856580748624519a711203156230,
    color 0x83425a19741a7a24305273586350869741573648a826108643120,
    reject 141,
    reject 141,
    color 0x492863a57a72a3604893518645879032aa9732818315106125760,
    reject 141,
    color 0x5a792a482849417053995a36730697584684273a478621130a210,
    color 0x13638857745356924369791a283859a0757612a86741200241530,
    color 0x547704a7864161460589618a79058627429637542912332850310,
    color 0x645a92316949838a526532a819a83450636584a95711200263410,
    color 0x3a3a97746198029403649a68746895073176894a861812204a120,
    reject 141,
    reject 141,
    reject 141,
    reject 141],
    reject 15,
    reject 15,
    branch [
    reject 15,
    color 0x42716473a639a5867243529a7876a5104a4569133621900945120,
    reject 0,
    color 0x359a281697a90478960a6791578a6045362875a34711223058210,
    color 0x365a498875876749a523116239558760441872a66513200214830,
    color 0x934369aa67249409857186395523048676172483a612150713290,
    color 0x456569394a9867431258a178325687504a5126498a13200241630,
    color 0x867452591a2a5409867561984693042571a974639a12178460280,
    color 0x497658755642673198a387a4935487902a9523848412100132560,
    color 0x437a70683929a9a56824728745389570a7498a638932411a60120,
    color 0xa15257432995346907847531a39074a56289657379162013a6210,
    color 0xa59643598027a46952893627516a59308758a693433271107a120,
    color 0x39813274082039a58642763479585930a457a683684211670a120,
    color 0x69746197328234587693648572a4638014519a63a312500851270,
    color 0x6aa97891742157492a3287a393598670497134685326100148620,
    color 0x45635897428354876193a91278687650457816427913200241530,
    color 0x732a2995484374795688a563954287a0158617237811600631290,
    color 0x65a143638519a5762484a59267a436108864a953452290098a120,
    color 0x758634a11a49a4768259623876817450a185976348293003a9120],
    reject 15,
    reject 15,
    reject 0,
    branch [
    reject 14,
    reject 32,
    reject 96,
    reject 46,
    reject 15,
    reject 15,
    reject 96,
    reject 15,
    reject 15],
    branch [
    reject 14,
    reject 14,
    reject 14,
    reject 14,
    reject 14,
    reject 14,
    reject 14,
    reject 14],
    branch [
    reject 32,
    reject 46,
    reject 110,
    reject 15,
    reject 110,
    reject 15,
    reject 15,
    reject 15],
    branch [
    reject 32,
    reject 32,
    reject 32,
    reject 32,
    reject 32,
    reject 32,
    reject 32],
    branch [
    reject 46,
    reject 128,
    reject 15,
    reject 128,
    reject 128,
    reject 62,
    reject 128],
    branch [
    reject 46,
    reject 142,
    color 0x85434162a89a942576869352a9356a40816a89536821100a93120,
    reject 15,
    reject 15,
    color 0x6472813aa7335829a4624a61945687903a8637415a12100348720,
    reject 62,
    reject 158,
    color 0x98351a43792a852476926783578135a0465891734512600768120],
    branch [
    reject 15,
    reject 15,
    reject 46,
    reject 46,
    reject 46],
    branch [
    reject 15,
    reject 15,
    reject 15,
    reject 142,
    reject 142],
    branch [
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    color 0x132a9465134a97456286a48728a6394059761a534621700579120],
    reject 15,
    reject 15,
    reject 15,
    branch [
    reject 15,
    reject 15,
    reject 15,
    color 0x735462a19a87a38659246287548976503179a864a821100534120],
    reject 15,
    reject 15,
    reject 15,
    reject 15],
    reject 95,
    reject 13,
    reject 13,
    reject 31,
    reject 31,
    branch [
    reject 13,
    reject 13,
    branch [
    reject 15,
    reject 15,
    reject 13,
    reject 13,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 13,
    reject 13,
    reject 16,
    reject 16,
    color 0x1985363a88a25649759a27435471a69087495a137422100a83120,
    reject 31,
    reject 13,
    reject 13,
    reject 13,
    reject 13],
    reject 15,
    reject 15,
    branch [
    reject 29,
    reject 29,
    color 0x2385398a0415a79638754a96a45987203923746878762110a5210,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 14,
    reject 14,
    color 0x3874693798a2695744287a516587a430974586a35421200a38120,
    reject 16,
    reject 16,
    color 0xa665283549a4756828a236735768a910414a8763482140039a120,
    reject 30,
    reject 30,
    color 0x57153a9399a64582746723a69153a740871a48634722100a65120,
    reject 93],
    reject 29,
    reject 29,
    reject 45,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 14,
    reject 14,
    branch [
    reject 14,
    reject 14,
    reject 14,
    reject 14,
    reject 14,
    reject 14],
    reject 16,
    reject 16,
    branch [
    reject 16,
    reject 16,
    reject 16,
    reject 16],
    branch [
    reject 30,
    reject 30,
    reject 30,
    reject 45],
    reject 30,
    reject 30,
    reject 45,
    reject 45],
    reject 13,
    reject 13,
    reject 13,
    reject 15,
    reject 15,
    reject 15,
    reject 31,
    reject 13,
    reject 13,
    reject 13,
    reject 13,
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
private theorem certify672_1344 : Classical.choose (branch_goal 5 [672, 1344]) :=
  from_hybrid_tree 5 [672, 1344] treecertify672_1344 (by decide +kernel)

private def treecertify672_2068_2240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    branch [
    color 0x84155763a7639169487a028154759a80637298652643122045310,
    reject 95,
    color 0x4a398142380a96a587690759a3206578497286a46513421207130,
    reject 95,
    reject 31,
    reject 31,
    reject 31,
    reject 31,
    color 0x7928a498306430576986a35714579a2082651a948a12413105230,
    color 0xa59824347309614937680825967067584781a4955813125602130,
    reject 95,
    color 0xa8a9708321542065789672a51358a09649361a846543612140320,
    reject 31,
    color 0x326a0745391896673984aa8362556708489416258511a20427130,
    reject 95,
    color 0x76a30449247572860936297185807639451836748412815310520,
    color 0x74963735397a20687a991467258a2406345a96138615210214570,
    reject 31,
    reject 31],
    branch [
    color 0x4a817a37295a16758099674586092587a8539a649a24631304210,
    color 0x3a54726710998a649853056398207586498612478711423205130,
    reject 95,
    color 0x9468756589a51370459a8a52869890a632a614732611322340150,
    reject 95,
    color 0x754936a15284a6397a0458675320856744a827165611823240130,
    reject 95,
    color 0x4a38255149a867790a6833627a907865478692458715321240130,
    reject 95,
    color 0x847659915853a560874a85749409736a274163821623211240350,
    color 0x6947a52737a498503a6385169206978544a285177513412160230,
    color 0x8459769a5265371790568568941068397271384a2643122140350,
    reject 95,
    color 0x78a2534847a1209687517492636497a8596715346a13612509320,
    color 0x894550728924a33708a4632a6577086546a741858716321420130,
    reject 95,
    color 0x262874571443493560858a2693620897434698a28617315012750,
    color 0x87305687a4524706a58a418368429063726834796715211340250,
    color 0x54a49780842350986a7871a25395784a6a1975637612310351420,
    color 0x7a76934726a580964232348a93978a04548391754912511508720],
    reject 47,
    branch [
    color 0x614925938565788570694465873a8710929374617621230341250,
    reject 95,
    color 0xa852359078945a14a065864519231987a867a2397641320241350,
    reject 95,
    color 0x83495a4562653a57968049875a2670984413987a7611320241350,
    reject 95,
    color 0x594870483965132905867456a28a657493176594a612132740120,
    reject 95,
    color 0x35787567456824963076378944169a205a1368958a12182043170,
    color 0xa7635149693226479802897619756308491a67458a1521a045320,
    color 0x56806793862a4136750492935a807856415a92787819123a20130,
    reject 95,
    color 0x65539752a48634908673182a910a7695496a57217641320241530,
    color 0x384994a084565847039a541872738a509175823a7a12712031240,
    color 0x5441a77968954a35a6940a3942697608568235172613122053140,
    reject 95,
    color 0x83376a701559950836489412624a673053518a725a12912608790,
    color 0xa87340723964536074881965727068954258961a6715312410230,
    color 0x534193a864702876905a47628748306a596a8534a612712051320],
    share 0x7a58938234613476aa3450989765835608742916a47142211075230 [(4176, 6), (4240, 10), (4416, 4), (4624, 4), (5248, 4), (5376, 8)],
    reject 95,
    branch [
    color 0x5179950a9652a871a6805843a7648603921468972a41322374150,
    color 0x7a342806547aa91505786319a649a647528795345712132630210,
    color 0x3653728657909841630a7a157644798639a634527212152043910,
    color 0x3815a29410478941507869638526840a7a3896749421235763120,
    color 0x394a0616a44786573920a593872a5749646279587612310251430,
    color 0x269487196403340a50786a493519a6057572a694a612132357210,
    color 0x752386763a9045498a5675394820148678a174927612130423150,
    color 0xa68572379aa4908654703371586509a84816945a9512312481230,
    color 0x758a3654963692406895a6192a7340758a7518427512310241360],
    reject 95,
    branch [
    color 0xa938a60728498743068751546a239756857826a46414321250310,
    color 0x32687527597a46481690a193a48a4089743986727612135042510,
    color 0x6a497325258495508649743968a804a3716874233812311706250,
    color 0x5a56913693a413927045826718508576489a5146a723217480320,
    color 0x629841a4925a3778530697653a8570864a897124a732511064230,
    color 0x3a628451a941606247803984a377358a1573169a7812795062540,
    color 0x9a54a79a284158326085747629a08364553897648417321250310,
    color 0x994a581340a337367095843618978294a12987548a25210541230,
    color 0x9a52a7406347395a90682271856608754536a9876413211850320,
    color 0x758266604534a949305725139a887a964497825a7512310241630],
    reject 95,
    share 0x5a39570266142a846487305938a5970687549547826841321290130 [(4624, 7)],
    reject 95,
    share 0x2a6358a75465094302968a79281659763a843871954861210143520 [(4672, 4), (5124, 9)],
    share 0x5985a206474a63420658976971253a7605948a35614481312190320 [(4612, 3)],
    share 0xa6479205413a4471a375609856378905876497865249a2213810230 [(5136, 10), (5248, 10)],
    reject 95,
    share 0x2765a19163785423570896813a599a26507495876a4794213041230 [(5124, 10), (5248, 6)],
    share 0x246907169a25a6337856048465794a98257352a3489851810341260 [(5124, 10), (5152, 2), (5184, 9)],
    branch [
    ],
    reject 95,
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
private theorem certify672_2068_2240 : Classical.choose (branch_goal 4 [672, 2068, 2240]) :=
  from_hybrid_tree 4 [672, 2068, 2240] treecertify672_2068_2240 (by decide +kernel)

private def treecertify672_2068_2368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    reject 15,
    reject 31,
    branch [
    color 0x74a7493351340a8050894296753057684a15469759211326a7120,
    color 0x83a457351926864065809a943585890a6912a7532741122063140,
    color 0xa32472a585964861357806592a7960a78784935a5743121032410,
    color 0x286a6057943284590567878249aa94065178256485311234a0130,
    color 0x936703a454a875247a8966751288469034a936716751120123450,
    color 0x535687846076953a905471a395848936773a29184712210213650,
    color 0x735694a506765a84a759389523793068a1798a266741120234150,
    color 0x5236a874697436437590885712996058429486714731120125630,
    color 0x96736458a93305430827673946858790a45168797612211204530,
    color 0x4937856538a572604a59356924891680a6a397183714120246150,
    color 0x345a942648a687759480aa6359467905892831565712211063240],
    reject 95,
    share 0x544232597860a6894819764078639a068574a794825762131305210 [(4368, 10), (4384, 3), (4624, 10), (4864, 10), (5136, 1)],
    reject 95,
    reject 31,
    reject 31,
    share 0xa325807698a6451479a8022835477469358a645a793571210143620 [(4356, 9), (4384, 6), (4624, 9), (5152, 10)],
    reject 31,
    reject 31,
    reject 31,
    branch [
    color 0x46893253a04743659786a2a695780691478213946757120142350,
    color 0x355a6746487569a0873949a4821701a5652396a16723120123540,
    color 0x653846323747065367908579483458a9678156247412211905230,
    reject 31,
    reject 31],
    reject 95,
    share 0x83675935496a4182680a797139829036247aa748163675210213450 [(5124, 8), (5152, 1), (5248, 4)],
    reject 31,
    branch [
    ],
    reject 95,
    branch [
    ],
    branch [
    ],
    reject 31,
    reject 31]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_2068_2368 : Classical.choose (branch_goal 4 [672, 2068, 2368]) :=
  from_hybrid_tree 4 [672, 2068, 2368] treecertify672_2068_2368 (by decide +kernel)

private def treecertify672_2068_4132 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    branch [
    color 0x42435581a0794794658a0896732a0798578a36596512316301420,
    reject 15,
    color 0x7a924869a60935310675827a416436a85a5317946852712104320],
    branch [
    color 0x4a529274673658701a594536829894a0194a7863611236103a720,
    color 0x572496a38638a59748506a6294125079819365876812314012340,
    reject 127,
    color 0x25446a295a7985780834649763186075291536a76712310312540,
    reject 127],
    share 0x87a974322582496483075869a6193565a708986a5146a1213107230 [(4368, 5), (4624, 10)],
    branch [
    reject 15,
    color 0x479a0412982147a5560786185927a3854157a6944532613860320,
    color 0x3565a17429306476875a928795a549086493a7866a12312041320],
    branch [
    reject 15,
    reject 15,
    color 0x86a9217209465493576a0a8657970586467a2584a513213401230],
    reject 15,
    reject 15,
    branch [
    reject 15,
    reject 15,
    color 0x8932492568a60a790653813764968470572981548535211407230],
    reject 15,
    reject 15,
    reject 15,
    branch [
    ]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_2068_4132 : Classical.choose (branch_goal 4 [672, 2068, 4132]) :=
  from_hybrid_tree 4 [672, 2068, 4132] treecertify672_2068_4132 (by decide +kernel)

private def treecertify672_2068_4164 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    reject 31,
    branch [
    color 0x85a4634372517069495802859679708a434869576512312014320,
    reject 127],
    branch [
    reject 15,
    reject 15,
    color 0x248973536049746598470956a83065784872619a8431212105230],
    reject 15,
    branch [
    reject 15,
    reject 15,
    color 0x4a8256a019a3575693480739158085764956871a8934212104230],
    reject 15,
    reject 15,
    reject 15,
    branch [
    ]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_2068_4164 : Classical.choose (branch_goal 4 [672, 2068, 4164]) :=
  from_hybrid_tree 4 [672, 2068, 4164] treecertify672_2068_4164 (by decide +kernel)

private def treecertify672_2068_4288 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    reject 31,
    reject 31,
    branch [
    reject 15,
    reject 15,
    reject 47,
    reject 47],
    reject 15,
    reject 15,
    branch [
    reject 47,
    reject 47,
    color 0x86a32071a5493570968a57631a602785471689a47928413410230],
    reject 47,
    reject 47,
    reject 47,
    branch [
    ]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_2068_4288 : Classical.choose (branch_goal 4 [672, 2068, 4288]) :=
  from_hybrid_tree 4 [672, 2068, 4288] treecertify672_2068_4288 (by decide +kernel)

private def treecertify672_2068_4416 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    reject 31]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_2068_4416 : Classical.choose (branch_goal 4 [672, 2068, 4416]) :=
  from_hybrid_tree 4 [672, 2068, 4416] treecertify672_2068_4416 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_2068 : Classical.choose (branch_goal 5 [672, 2068]) := by
  apply from_cover_goal 4 [672, 2068] [2240, 2368, 4132, 4164, 4288, 4416] [0, 32, 0, 16, 32, 16, 16, 16, 32, 0, 96, 0, 96, 32, 32, 0, 32, 32, 32, 0, 16, 16, 16, 32, 16, 16, 16, 16, 16, 32]
  · decide +kernel
  · apply (Classical.choose_spec (cover_goal 4 [672, 2068] [2240, 2368, 4132, 4164, 4288, 4416])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_goal 4 [672, 2068, 2240])).mp certify672_2068_2240 ht
    · exact (Classical.choose_spec (branch_goal 4 [672, 2068, 2368])).mp certify672_2068_2368 ht
    · exact (Classical.choose_spec (branch_goal 4 [672, 2068, 4132])).mp certify672_2068_4132 ht
    · exact (Classical.choose_spec (branch_goal 4 [672, 2068, 4164])).mp certify672_2068_4164 ht
    · exact (Classical.choose_spec (branch_goal 4 [672, 2068, 4288])).mp certify672_2068_4288 ht
    · exact (Classical.choose_spec (branch_goal 4 [672, 2068, 4416])).mp certify672_2068_4416 ht

private def treecertify672_2084_2128 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    branch [
    color 0x128259a65746a307689341a87a78430598a792547a43121503210,
    reject 0,
    color 0x24747651856398a0a57689a12a9260487a9837565611234320410,
    color 0x6483275154864a990a537867a9575098497a83165611232340120,
    color 0x39658a6a43957a192407871a8250867541a738468712130546320,
    color 0x89626a793405a49085725a6713a0791645718a345713252146320,
    color 0x4392662538594307598763a427a4059681598734691a21087a120,
    color 0x7a22a64657089373098568397459403761a62984871512163a250,
    color 0x6783398a5396497075814278574182069a9617249815230241350,
    color 0x1669a42785a634087595a18962a08936449672a39a52171704210,
    color 0x2499753506605a76418a8297438a7490664a8379461321210a320,
    color 0xa9816277249813a4096588371645043794829a739425160635210,
    color 0xa450153869172978693769a3865784a0228465a17643210124530,
    color 0x19a23478567a46307a5571896409657836532a848a28121403210,
    color 0x553a98742a8183728960562537a806574974561aa611324029130,
    color 0x5528a344631769380672671543a7609583198a547a14212058320,
    color 0x7a904162975a882517a58a31738975604a2498537a13420423910,
    color 0x69804a93a773538765972384a25a91806a876924a811240426130,
    color 0x6632a28459749570826a86571491086a23216a848917153540370,
    color 0x83437540769088296535738966345980298423577512171602410],
    reject 15,
    branch [
    reject 0,
    color 0x49537647a610886045aa69372152a946828453a98671230329170,
    color 0x584622564709a79793a40865a34a570693947a654611231035120,
    color 0x29634a946153a527a096472a5860867544578a136511237309120,
    color 0x59446582750a1a828759754633619740842318698661320329150,
    color 0xa8679569a821a375098375a465041276951673946714230235180,
    color 0x526a493627489483059671867a364508983529a48417121905270,
    color 0x794745625a9160a9074365849a4582067a2496585612313107230,
    color 0x28924516a709536587981735679a52804769a3245a14130364210,
    color 0x4357746745a098a041658a96768a530722968a352613212108340,
    reject 15,
    reject 15,
    reject 15,
    color 0x33a472a7057584956101a483694870635845613a8a12812034720,
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    reject 15],
    reject 0,
    branch [
    color 0x2aa6940789168345175a6942376896705418a5797814232350120,
    color 0x435a670465273896aa958273a5986907498146727513120124630,
    color 0x6459a713a73a8945608a793489082457681627547813210256130,
    color 0x49686a09427628554857013574609634834289768a13121730250,
    color 0x2387a4579193457068574368a46298075816a5249813210a26130,
    reject 15,
    reject 15,
    color 0xa83617a0526494590863594879640537a5972a644523121730210,
    reject 15,
    reject 15,
    reject 15,
    color 0xa4236376608a437839a7a51385210897647852617612540521430],
    branch [
    color 0x53897a927a851962806577142696704851a387549813213460320,
    color 0x853692494a9768a6370543a57190576844981a767a12312105230,
    color 0x98353188a57294a4075693a41562403894962a53a926170673210,
    reject 15,
    color 0x3195657a089465348709226437875a861928157a7612340421530,
    reject 15,
    reject 15,
    reject 15,
    color 0x438744a697036a9501a723629588a31977582a437312650251460],
    share 0x94856384632675057035a7862915a816a903a397842174121023450 [(4368, 7), (4624, 10), (4672, 2), (5136, 9), (5152, 7)],
    branch [
    color 0x844565a927a236539604713758a0675847824965a713121904230,
    color 0x863a93771678a940658912a4592408576a985364a812130542310,
    color 0x396781928a8496720347249154056798351a3687832151a450620,
    reject 15,
    color 0x435847368093265576aa4197839207a8528a51745761210124360,
    color 0x31758a94097865364a9a3972454801a767a265817812320241530,
    color 0x647320187596a46395987a3718284620985697a17412350251630,
    color 0x534634563a27907628089a75647608391a8146371795121024350,
    color 0x58493056a17874a73491a824539624087876392a4765210213650,
    color 0xa46387950398634617a57246938a06751756a2897812420251340],
    share 0x43866419a7a4756a3075982a3687982035649385624a81210523170 [(4612, 2), (4624, 7), (5152, 4)],
    share 0xa12a9866844752176a824095375289085674514a986541323970130 [(5136, 10), (5184, 10)],
    branch [
    reject 15,
    reject 15,
    reject 15,
    color 0x758487694803915567892684a924a3507693a7247531210126380,
    color 0x2874019584967967508468325350a476969518344912312370120,
    color 0x34a196954308683094a58a62437142a89a5839217412650251360],
    branch [
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    color 0x3654938644a08972850a967354170a968681974aa727121026450,
    color 0x463514623709882964a928743a7590836683a5979757121026510],
    branch [
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    color 0x394593678324778104615679830689a5267281396754210215340],
    reject 15,
    reject 15,
    reject 15,
    branch [
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    color 0x354a654927819a5708368713597350a649a658744721124036210],
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    branch [
    ]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_2084_2128 : Classical.choose (branch_goal 4 [672, 2084, 2128]) :=
  from_hybrid_tree 4 [672, 2084, 2128] treecertify672_2084_2128 (by decide +kernel)

private def treecertify672_2084_2192 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    branch [
    reject 0,
    color 0x5485a969643782013708925a727a80956a2576487661231035410,
    color 0x947560347389a67320a655a1378a950868695a175612132180920,
    color 0x64a593785947786a04578516a203a6589291a8465612312103270,
    reject 127,
    color 0x943545971786a72a1048469a7a3804962a6314582652312083570,
    reject 127,
    reject 127,
    reject 127,
    color 0x345426a7903685a587046a489716918a59a385717621230152340,
    reject 127,
    color 0x247318678476453a76093a85140653927a4657988612182503410,
    reject 127,
    color 0x784a425095344203a79063586270687548a796547a11231638120,
    reject 127,
    color 0x4653a9194823757406958267a90765a84635791a7621230145320,
    color 0x471306a8456275904837a869146250a13a8923468a12789310270,
    reject 127,
    reject 127],
    branch [
    color 0xa16335234178a5672032586a4409576839a187648378a12405120,
    reject 0,
    color 0x7959a14642a075362842a61844075869386795a3a611520329710,
    color 0xa6764729820425a4193873a9671085764918534a3915230416520,
    color 0x85724364290767a4950a17964a6490583138a4969612318013270,
    color 0xa48956a25780410152768934726873a0136284797661325013a50,
    color 0x1967548831a73305a9164217545709863a395682932a720264810,
    color 0x879a585172343696927043a6987078654a547918a611320425130,
    color 0x5a493237a809615086746815992a68457657a3848511230942310,
    color 0x657a45528326991307aa68193309785647463a58a711420894210,
    color 0x2a3507758961453196a6a31494986302579a63288912470425710,
    color 0x6734974a23a97588296041625890586744a137655615132801320,
    color 0x1637a6a78024925981a874296459086733a157847a25310493520,
    color 0x83a25634074a329a857537a92a794360117548937812158091420,
    color 0x946549952034a3182a794a3867970856462a18755a11320826130,
    color 0x738962a2794865180573a5164485a9067a7352849811320473210,
    color 0x99a64272239485071a38a51673780956463758a48411826530210,
    color 0x735924843a9a643609887a362a658207958194722812541075130,
    color 0x327a864a28a453780692a47569643a05897163845619213097120,
    color 0x87365230466922a458345987a4680359151a49878512170371620],
    reject 127,
    branch [
    reject 0,
    color 0x89554a1a76a095893673621872679450a487529a7611230234510,
    color 0x635843279a78209a8960457a291405a7678136a54612136105320,
    color 0x78554834a709649647019678a39620a8431a64899612312013270,
    color 0x5652401282a7378a8469148396567950aa9783657641320354210,
    color 0xa65846359590758014a4a97653942a06837a48694612312103250,
    color 0xa57a23966293837384019198a565680749a52846781452104a230,
    color 0x325897966a3152456087924864086a97183a7514a914230157320,
    color 0x85a95464a168a20379619a52337689054682a5749613120234810,
    color 0x365a0326905727486599a7168a52478038759431471231418a260,
    color 0x4574863680a960559834754276979a50827153869621231302140,
    color 0x44862a5962917a550786917a290738465157a894a913213840320,
    color 0x3581696508547286a70942756918506437a31485a6123a2043120,
    color 0x24a0744a866923804575278345376029a78319568311283650140,
    color 0x6594617aa70659738a2564958318a490673891a44612132038720,
    color 0x6524839651607357a80a974388740a95648957a6a612312014230,
    color 0x75a472486a076954830a3562884910567369587a5621231034120,
    color 0xa53481906787949825a547a836a75430949a61575612312304120,
    color 0x686993340759870326a75a683a673058181749658912142a51420],
    reject 127,
    reject 0,
    branch [
    reject 96,
    branch [
    reject 32,
    reject 32,
    reject 32,
    reject 32,
    reject 32],
    color 0x877a3891a264a3723404928564065978318649a7a415612508120,
    color 0x318a495957983a1734702a9826506758461284954816324260130,
    color 0x38562696497829a5a03234a5741759086a4756897a12731034120,
    color 0x763a5269a59027454859a3a168790867417823646a13120431250,
    color 0x4a6329a67864901185783615753978062548a2697512345203410,
    color 0x475a96539687010a9853248155843920a2654a837312163024610,
    color 0x698a40247298a7545968051983773965a25134677a13120361280,
    color 0x3473a6569492aa74a807842535031879a86973517112561208640,
    color 0x659941aa79386423102846a194765908358714398a26517035720,
    color 0x849356731628a964a7057a8435a60498228497a67412571025910],
    share 0x91a834824a637a257684105963759a0658742497816671320514230 [(4384, 3), (4624, 10), (4864, 2), (5152, 7), (5248, 9)],
    share 0xa479372563a824547956089814728046937563a1954951210186320 [(4384, 3), (4864, 5), (5124, 10), (5152, 10), (5248, 10), (5376, 2)],
    reject 127,
    branch [
    reject 127,
    reject 127,
    color 0x938458156290764297065a7341a370859176359aa734126021840,
    color 0x7a769425365858183470918379605876426a4175a512123904230,
    color 0xa42378a05739692240319648a45809673345a1898312815614520,
    color 0x349828567965041630895768357360491a2493757612724051280,
    color 0x34236286145068759a4605698723a0984a7198437412751053120,
    color 0x8368a410230969795607825a44670958314687539421712538120,
    color 0x675548143a96780697474a518458390a63a28495a712123205310,
    color 0x458929639867546301986745335746089246a7857512721034210],
    reject 127,
    reject 127,
    reject 127,
    branch [
    color 0x38a62765345056347308a9483a71a8695a6579817121241042630,
    reject 127,
    color 0x437952566082678486795a961545a740894387a17521310143260,
    reject 127,
    color 0x7583576946250346a083a2784413807958463a757521261043120,
    reject 127],
    share 0x94623575265320a48a7a49806a174974096519847628711230613a0 [(5136, 10), (5184, 3), (5248, 9)],
    reject 127,
    share 0x2173a5267268378440879a3a927159304a18a568493831560415670 [(5124, 2), (5136, 2), (5152, 2)],
    reject 127,
    branch [
    ],
    reject 127,
    branch [
    ],
    branch [
    ],
    reject 127,
    reject 127]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_2084_2192 : Classical.choose (branch_goal 4 [672, 2084, 2192]) :=
  from_hybrid_tree 4 [672, 2084, 2192] treecertify672_2084_2192 (by decide +kernel)

private def treecertify672_2084_2240_2320 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    reject 0,
    color 0x743565248139a2094601a7986267805a4a8456738651231034210,
    color 0x5a2469078298932405678183a4543a0977a59643a911561640280,
    color 0xa4357384590687a86a024167560758a496a415375612312104320,
    color 0x167a9a458792423305968965a3743017832875a4a721451860290,
    color 0x7445a83a8201309967857469a93a745086859a745612312104320,
    color 0xa4756035623847550a7489678a184076538465a186121321a0320,
    color 0x635473793a1414068592a9476a401397859618439782652850120,
    color 0xa49584659a36740817526978a837690a473a45865612312104320,
    color 0x4758309532952a16140899a7268068754679345a5612136840320,
    color 0x246935a5390771607688a16456a94285762a35944a12134702310,
    color 0x1638274a4550639a6787839147394560a84923756721821509210,
    color 0xa8639175296243098677863a54638705995761a48912410453120,
    color 0xa56a8143394595064308a6935287680547846a198412132096120,
    color 0x83a89027a3416056807487a59769a0852a7356849712931562310,
    color 0xa4860a762413857329459218738579604965873a871152024a610,
    color 0x76946a3548723297a04a27938581079344596a188415260315620,
    color 0x35424a307647962395aa254937598a4019176854a511260631720,
    color 0x5a366a24194353807596439a8928a076575816a45a12812940130]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_2084_2240_2320 : Classical.choose (branch_goal 3 [672, 2084, 2240, 2320]) :=
  from_hybrid_tree 3 [672, 2084, 2240, 2320] treecertify672_2084_2240_2320 (by decide +kernel)

private def treecertify672_2084_2240_2816 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    color 0x63122a78239755690a398741a4590867335879648914521064210,
    reject 0,
    color 0xa82897147303740859664a51962a4897347265a39711250538210,
    color 0x466738927630a97a45602598a477a95831547863a912341805120,
    color 0x25a744a64251340867995817637608a5482a65736711320358210,
    color 0x1637032763a899a2748565a2647a418094169a5367551329a0120,
    color 0x56923a827078440856975a49341693a7892764a36711520481250,
    color 0x744aa380346972689357a2786a35876041a692849a15120625130,
    color 0x6a922547295874087591a4386735840699758643a913120463210,
    color 0x375978903518a276549428a7665841a0969a41534921230a38120,
    color 0x8330a1595439a28546796453a16583a07a4781634821792790120,
    color 0x871241951459a240a5768a79386305a94658a7437563210463120,
    color 0x7854293a82a51406859153a6863a8507924a79638517123607210,
    color 0x546147029838a2946759a8547a6498503a671943791531230a120,
    color 0x89372580496985a67132426a9718576044568379a912130345820,
    color 0x9762a634275717504963148594593708684926a39318123058210,
    color 0x35a628893099a274658a6342735a17608718a453671214045a120,
    color 0x778650876892940365724573a43201689962841a3811253540170,
    color 0x65377a902899a27584648293aa94871055a6487367112303a5120,
    color 0x4382987663826795a406a493759876032a6371587812514502140]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_2084_2240_2816 : Classical.choose (branch_goal 3 [672, 2084, 2240, 2816]) :=
  from_hybrid_tree 3 [672, 2084, 2240, 2816] treecertify672_2084_2240_2816 (by decide +kernel)

private def treecertify672_2084_2240_3088 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    reject 0,
    color 0xa255401843589677a961a36796798504294672a37612130324510,
    color 0xa6175843093694a8039461926856708543894a714812732510720,
    color 0xa862783943a645950879257417014296819a67846a12530712350,
    color 0xa436451894a852335096738a57997208472963848a11260671250,
    color 0xa98193a18246692370472839a367095844156a795a25715043120,
    color 0x835a74632a6941679045891278a578064683a451a612132057320,
    color 0x93a7096378534150768418526264a09575628a74a512132740310,
    color 0x938a575662507764a98316785a42381098492713892136901a250,
    color 0x265a94357354390846737584640276539a967825a311281809210,
    color 0x55346883409a6722796842a5718a04756867531a7611230415320,
    color 0x79258646a58993a08671a472660739458937a1845a12312410320,
    color 0x946a3874795273708696a43814a32605989523648911580514270,
    color 0x33474925467096053924926185a2870436a327489511865803710,
    color 0x952498a538607618459707368257a0964a1765835612132034120,
    color 0x75145a86a390653746976891a6982a705a2975484621231038210,
    color 0x6554934a76368a108594825a7854a907639768a49612312014320,
    color 0x869a657a213976a30947986454870965354283675721521048210,
    color 0x6392a358404a33587699a763525169a0469527149a12170742130]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_2084_2240_3088 : Classical.choose (branch_goal 3 [672, 2084, 2240, 3088]) :=
  from_hybrid_tree 3 [672, 2084, 2240, 3088] treecertify672_2084_2240_3088 (by decide +kernel)

private def treecertify672_2084_2240_3328 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    reject 0,
    color 0x2458998a635704927a8384672146a7905a7641935661231034120,
    color 0x395531898aa4724a109785a2719079a5874853267641230245310,
    color 0x92376a34803a94675988536a485a2730974a59234a11261087210,
    color 0x3a673a46705819a45682794875351480a78a5963856219209a120,
    color 0x6955292469a744807595764a340137869a4827637811328301250,
    color 0x39545aa7696108453702968a734479065915647a4612132035120,
    color 0x36404684262788072a593587a758930418a4791397121691a3620,
    color 0x78972439a069a52674886452a5a48360915a6743a612170395120,
    color 0x7836a20768a9a42876535769216453a085a981735621591903120,
    color 0x65503089a3a299a562847a369543a570849861537341261840120,
    color 0x269476a49247140687917846a6807a35998a25633913123a08210,
    color 0x29533540897953a847615a764a7296803a6489216416210813250,
    color 0x337184975682a8709547a542349560a315648391a912672031620,
    color 0x35417485696952487a53038692797a0647486a195612132034120,
    color 0x6734597816a678503944892538795a02652873969612410312740,
    color 0x368215704659a6547284872a9a8739105a194573472184a903120,
    color 0x95684670a3524a195879647288743960a4378a967612312014320,
    color 0x67734a103599a75482634569aa89643079a1784353125120a7120]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_2084_2240_3328 : Classical.choose (branch_goal 3 [672, 2084, 2240, 3328]) :=
  from_hybrid_tree 3 [672, 2084, 2240, 3328] treecertify672_2084_2240_3328 (by decide +kernel)

private def treecertify672_2084_2240_4144 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  share 0x23a654a896642371581079956378457980611975862173124025430 [(4228, 8), (4612, 7), (4672, 10), (4864, 8)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_2084_2240_4144 : Classical.choose (branch_goal 3 [672, 2084, 2240, 4144]) :=
  from_hybrid_tree 3 [672, 2084, 2240, 4144] treecertify672_2084_2240_4144 (by decide +kernel)

private def treecertify672_2084_2240_4164 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  share 0x358a4891514576a2a629078482563707685474a9653741230639120 [(4240, 10), (4384, 2), (4624, 9), (5136, 2), (5376, 9)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_2084_2240_4164 : Classical.choose (branch_goal 3 [672, 2084, 2240, 4164]) :=
  from_hybrid_tree 3 [672, 2084, 2240, 4164] treecertify672_2084_2240_4164 (by decide +kernel)

private def treecertify672_2084_2240_4176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    color 0x8a28a5672793739456098134786018a7995284139751620415260,
    color 0x324396868a5054280937a57a2419a584376539817512160143620,
    color 0x89a516070568a4732563976424289170547a83192751234130860,
    color 0x4853a19639655a04278097465285480a96374a257921731024310,
    color 0xa36404817824659476a795a48768a50235a276388713210235140,
    color 0xa4836055969765a7428398741526978033a182757521410123640,
    color 0x843375269679860948aa8174654a6307976a15437421215103520,
    color 0x6a3514286a697475098a784958593a06128954139531720163270,
    color 0x74856548506a9a534989a8235361a89043921a477412620231650]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_2084_2240_4176 : Classical.choose (branch_goal 3 [672, 2084, 2240, 4176]) :=
  from_hybrid_tree 3 [672, 2084, 2240, 4176] treecertify672_2084_2240_4176 (by decide +kernel)

private def treecertify672_2084_2240_4228 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    reject 32,
    color 0xa9831807729366752908a3a725407a14615486739823451450120,
    color 0x6386741503198a924586775a69319370887695a39824152a04120,
    reject 64,
    color 0x928397a15463087642095a385248950a645186737a14312068120,
    color 0x49650553926a73a75804964978280a763173a6827312143240190,
    color 0x59a2963a791847a46095887156932407a28514636818210473290,
    color 0x485483a9a135067829405a923647469a856184733925231078120,
    color 0x663a5100941389a452867547936976a0871948534925142830120,
    color 0x958498463067532a47918428a595a680737249a57a12731032610]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_2084_2240_4228 : Classical.choose (branch_goal 3 [672, 2084, 2240, 4228]) :=
  from_hybrid_tree 3 [672, 2084, 2240, 4228] treecertify672_2084_2240_4228 (by decide +kernel)

private def treecertify672_2084_2240_4240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    reject 128,
    color 0x768a8133384a29a52044275184065978351986a3a361210945620,
    color 0x67838948a6a5392073445a619407598633a149855421512107820,
    reject 80,
    color 0x596938a736842a2540969724a40859763a415973a421813105820,
    color 0x9364561a3862a5187608a37598479a036746398a3724215014250,
    color 0xa5438613408a675149073579128379684862794a7312520241650,
    color 0xa6471390385a864051a6a41254570968378254635312723260710,
    color 0x457387a9956a9a584078425634620783926147897912310362150,
    color 0x83924556706a867a91392a7344283a90646738957a12471062810]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_2084_2240_4240 : Classical.choose (branch_goal 3 [672, 2084, 2240, 4240]) :=
  from_hybrid_tree 3 [672, 2084, 2240, 4240] treecertify672_2084_2240_4240 (by decide +kernel)

private def treecertify672_2084_2240_4356 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  share 0x3a97654522689783894301a67a861906875492a4517681320174230 [(5136, 4)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_2084_2240_4356 : Classical.choose (branch_goal 3 [672, 2084, 2240, 4356]) :=
  from_hybrid_tree 3 [672, 2084, 2240, 4356] treecertify672_2084_2240_4356 (by decide +kernel)

private def treecertify672_2084_2240_4368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  share 0x26753a949982651440687931875687306a54582a4736a1120453210 [(4612, 3), (5248, 2)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_2084_2240_4368 : Classical.choose (branch_goal 3 [672, 2084, 2240, 4368]) :=
  from_hybrid_tree 3 [672, 2084, 2240, 4368] treecertify672_2084_2240_4368 (by decide +kernel)

private def treecertify672_2084_2240_4384 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  share 0x24865a47537269436589a037948a5810a9761976482671123025130 []

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_2084_2240_4384 : Classical.choose (branch_goal 3 [672, 2084, 2240, 4384]) :=
  from_hybrid_tree 3 [672, 2084, 2240, 4384] treecertify672_2084_2240_4384 (by decide +kernel)

private def treecertify672_2084_2240_4416 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  share 0x39547498a579754180376a168432a032985768a54327a1261260910 [(4612, 10), (5248, 3)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_2084_2240_4416 : Classical.choose (branch_goal 3 [672, 2084, 2240, 4416]) :=
  from_hybrid_tree 3 [672, 2084, 2240, 4416] treecertify672_2084_2240_4416 (by decide +kernel)

private def treecertify672_2084_2240_4612 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    reject 48,
    reject 48,
    color 0xa836246979537475a0386815a3908759479a86217512210614230,
    color 0x6334014a76238a94628572897357531069a7581367192a05a9120,
    color 0x645967436852a310a7459986a17840965a3257687812231530210]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_2084_2240_4612 : Classical.choose (branch_goal 3 [672, 2084, 2240, 4612]) :=
  from_hybrid_tree 3 [672, 2084, 2240, 4612] treecertify672_2084_2240_4612 (by decide +kernel)

private def treecertify672_2084_2240_4624 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    reject 144,
    reject 144,
    color 0x49a371533582679860aa827644670985386917543812210549120,
    color 0x9a2689a13792a463508724a8545809673465893a6331217014920,
    color 0xa5785635a967a9437012149634095386797642587612120324510]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_2084_2240_4624 : Classical.choose (branch_goal 3 [672, 2084, 2240, 4624]) :=
  from_hybrid_tree 3 [672, 2084, 2240, 4624] treecertify672_2084_2240_4624 (by decide +kernel)

private def treecertify672_2084_2240_4672 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  share 0x376a86759026519a25486783945a81936a07415a783754142a09120 [(5124, 1), (5136, 2), (5152, 3), (5248, 3)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_2084_2240_4672 : Classical.choose (branch_goal 3 [672, 2084, 2240, 4672]) :=
  from_hybrid_tree 3 [672, 2084, 2240, 4672] treecertify672_2084_2240_4672 (by decide +kernel)

private def treecertify672_2084_2240_4864 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  share 0x375847045626a92a69348797a635518697048472a15891123250130 [(5152, 10)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_2084_2240_4864 : Classical.choose (branch_goal 3 [672, 2084, 2240, 4864]) :=
  from_hybrid_tree 3 [672, 2084, 2240, 4864] treecertify672_2084_2240_4864 (by decide +kernel)

private def treecertify672_2084_2240_5124 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_2084_2240_5124 : Classical.choose (branch_goal 3 [672, 2084, 2240, 5124]) :=
  from_hybrid_tree 3 [672, 2084, 2240, 5124] treecertify672_2084_2240_5124 (by decide +kernel)

private def treecertify672_2084_2240_5136 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_2084_2240_5136 : Classical.choose (branch_goal 3 [672, 2084, 2240, 5136]) :=
  from_hybrid_tree 3 [672, 2084, 2240, 5136] treecertify672_2084_2240_5136 (by decide +kernel)

private def treecertify672_2084_2240_5152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_2084_2240_5152 : Classical.choose (branch_goal 3 [672, 2084, 2240, 5152]) :=
  from_hybrid_tree 3 [672, 2084, 2240, 5152] treecertify672_2084_2240_5152 (by decide +kernel)

private def treecertify672_2084_2240_5184 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_2084_2240_5184 : Classical.choose (branch_goal 3 [672, 2084, 2240, 5184]) :=
  from_hybrid_tree 3 [672, 2084, 2240, 5184] treecertify672_2084_2240_5184 (by decide +kernel)

private def treecertify672_2084_2240_5248 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_2084_2240_5248 : Classical.choose (branch_goal 3 [672, 2084, 2240, 5248]) :=
  from_hybrid_tree 3 [672, 2084, 2240, 5248] treecertify672_2084_2240_5248 (by decide +kernel)

private def treecertify672_2084_2240_5376 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_2084_2240_5376 : Classical.choose (branch_goal 3 [672, 2084, 2240, 5376]) :=
  from_hybrid_tree 3 [672, 2084, 2240, 5376] treecertify672_2084_2240_5376 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_2084_2240 : Classical.choose (branch_goal 4 [672, 2084, 2240]) := by
  apply from_cover_goal 3 [672, 2084, 2240] [2320, 2816, 3088, 3328, 4144, 4164, 4176, 4228, 4240, 4356, 4368, 4384, 4416, 4612, 4624, 4672, 4864, 5124, 5136, 5152, 5184, 5248, 5376] [0, 16, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  · decide +kernel
  · apply (Classical.choose_spec (cover_goal 3 [672, 2084, 2240] [2320, 2816, 3088, 3328, 4144, 4164, 4176, 4228, 4240, 4356, 4368, 4384, 4416, 4612, 4624, 4672, 4864, 5124, 5136, 5152, 5184, 5248, 5376])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_goal 3 [672, 2084, 2240, 2320])).mp certify672_2084_2240_2320 ht
    · exact (Classical.choose_spec (branch_goal 3 [672, 2084, 2240, 2816])).mp certify672_2084_2240_2816 ht
    · exact (Classical.choose_spec (branch_goal 3 [672, 2084, 2240, 3088])).mp certify672_2084_2240_3088 ht
    · exact (Classical.choose_spec (branch_goal 3 [672, 2084, 2240, 3328])).mp certify672_2084_2240_3328 ht
    · exact (Classical.choose_spec (branch_goal 3 [672, 2084, 2240, 4144])).mp certify672_2084_2240_4144 ht
    · exact (Classical.choose_spec (branch_goal 3 [672, 2084, 2240, 4164])).mp certify672_2084_2240_4164 ht
    · exact (Classical.choose_spec (branch_goal 3 [672, 2084, 2240, 4176])).mp certify672_2084_2240_4176 ht
    · exact (Classical.choose_spec (branch_goal 3 [672, 2084, 2240, 4228])).mp certify672_2084_2240_4228 ht
    · exact (Classical.choose_spec (branch_goal 3 [672, 2084, 2240, 4240])).mp certify672_2084_2240_4240 ht
    · exact (Classical.choose_spec (branch_goal 3 [672, 2084, 2240, 4356])).mp certify672_2084_2240_4356 ht
    · exact (Classical.choose_spec (branch_goal 3 [672, 2084, 2240, 4368])).mp certify672_2084_2240_4368 ht
    · exact (Classical.choose_spec (branch_goal 3 [672, 2084, 2240, 4384])).mp certify672_2084_2240_4384 ht
    · exact (Classical.choose_spec (branch_goal 3 [672, 2084, 2240, 4416])).mp certify672_2084_2240_4416 ht
    · exact (Classical.choose_spec (branch_goal 3 [672, 2084, 2240, 4612])).mp certify672_2084_2240_4612 ht
    · exact (Classical.choose_spec (branch_goal 3 [672, 2084, 2240, 4624])).mp certify672_2084_2240_4624 ht
    · exact (Classical.choose_spec (branch_goal 3 [672, 2084, 2240, 4672])).mp certify672_2084_2240_4672 ht
    · exact (Classical.choose_spec (branch_goal 3 [672, 2084, 2240, 4864])).mp certify672_2084_2240_4864 ht
    · exact (Classical.choose_spec (branch_goal 3 [672, 2084, 2240, 5124])).mp certify672_2084_2240_5124 ht
    · exact (Classical.choose_spec (branch_goal 3 [672, 2084, 2240, 5136])).mp certify672_2084_2240_5136 ht
    · exact (Classical.choose_spec (branch_goal 3 [672, 2084, 2240, 5152])).mp certify672_2084_2240_5152 ht
    · exact (Classical.choose_spec (branch_goal 3 [672, 2084, 2240, 5184])).mp certify672_2084_2240_5184 ht
    · exact (Classical.choose_spec (branch_goal 3 [672, 2084, 2240, 5248])).mp certify672_2084_2240_5248 ht
    · exact (Classical.choose_spec (branch_goal 3 [672, 2084, 2240, 5376])).mp certify672_2084_2240_5376 ht

private def treecertify672_2084_2320 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    reject 15,
    branch [
    reject 0,
    color 0x9a54a68436387490854547a26271560986932a877611230215340,
    color 0x545a07649968975360578a2835646902718473297612131320450,
    color 0x4755836478703a064a5196827826a590451436982613212014370,
    color 0x584631564308147a061788a5726a7965475839a47621230245310,
    color 0x87a431652983976605826947a608a94719358614a811232470320,
    color 0x36347879a958086540319a847a5120376473651a7a12142056280,
    color 0x3950684723a6168541a07581972a7298684735a67641230254310,
    color 0x68496253a3078579184a159679578640245782967611230245310,
    color 0x574469515749786049a39864560328a577a536822612312803140,
    color 0x3550324969a385747850664978146829a8a467217611230214350,
    color 0x4528994537a283506877843695a60794164785197611320214530,
    color 0x55408142686759a65784376598649703187291347623120134250,
    color 0x283741840264730965856a872a83456796a831944619210793120,
    color 0x2490535983746484697027846917a1682863a1957652130125340,
    color 0x54752957a14089a8a60a98437247068958a927454612313015230,
    color 0x24365657489148073a951893a589a40274a786257612130325410,
    color 0x789066895368a47086961497329430158a5842135914172370260,
    color 0xa5664721a938054708a2875697645803aa3817694613212035120],
    branch [
    reject 0,
    color 0x486974a6a293560578085a917391807641a578345913252014320,
    color 0x52479849034536a987624293167756804465971a6713120128530,
    color 0x2374757684a5a436087a81625906843575a617846a13212109320,
    color 0xa8a32924867564a4659089764a1530978724a1939513120183260,
    color 0x6167949a13584084063893126357690843826497a827125207510,
    color 0x89552347204573984564a67987648a10316428971663121093250,
    color 0x275963a483594a064150958372664078939a46879611232081a20,
    color 0x3a558524739a816940aa476599260785191a86737661232031840,
    color 0x25447670838a63508978357a9739a52647a916349319212604180,
    color 0x75504269231a986397485398752578064489671a8711230634120,
    color 0xa859393a498760168072a4615480a2659326a5848411234502310,
    color 0x5239776a426124753083a6197269047a8238a5498918150453210,
    color 0x27a9a6724164335980785629a8930456718763547913210658120,
    color 0x45a59254720a8463a70858375698379646a281797613121043250,
    color 0x85394464a179a503087795a2878a6509347a85965613212013420,
    color 0x67908a2a816423758095a3796742a936829735848916150357210,
    color 0x835803a620967a37540946758205a689372389a67812141a43210,
    color 0x85772481a69a04598072a3578a7650934938154a5613212043120],
    reject 0,
    branch [
    reject 96,
    reject 32,
    reject 96,
    color 0x2971358506870a450a63983712668750419463783614232491520,
    color 0x94a8364519a322405678257465647908351936846313210785120,
    reject 48,
    reject 112,
    color 0x7893a19874a23a813202465174089657357a86495316520649810,
    color 0x28a483687a914230967504259870a478696725349432151506310,
    color 0x35748a689237563a940582a9737602a8441938a77612510214350,
    color 0x468534932590769a78482761a421856097564a197612173028530,
    color 0x66a3974783451788560a97326408926759168a2484132102a9130],
    share 0x9729a5156142a89487647a09352876086754a492618781323605130 [(4384, 4), (4624, 2), (5152, 8)],
    share 0x8476563a759a843497056879a451614920783a89724981230216350 [(4228, 2), (4384, 5), (4864, 3), (5248, 8)],
    share 0x749539a62430287a356a8354836a195609746425a79571120146230 [(4416, 8), (4624, 8), (4672, 2), (5376, 7)],
    branch [
    reject 128,
    reject 128,
    color 0x89a845475a9262a06876298757148905a576a3845a13231304120,
    reject 80,
    color 0xa3615359478126a04a8489625487026931a689478753210243150,
    reject 160,
    reject 160,
    color 0x55494a6743120a78694672859a936087429837a58732121056310,
    color 0x35a4569673956980783a124673497a06884a72597612120234510,
    color 0x79274658214980a40379458a2456970833a817497912613806120],
    branch [
    color 0x583769299783914a25406a1756806758432564a97521130482310,
    color 0x34676192a9871483a0975a8465a29037159872317121584035240,
    color 0x3a892564760480645a89796318587936414872936915123701250,
    color 0xa35519674970756485a26a58928430a6761732499731212043150,
    color 0x635a6149a67859073865689748439705278351945712210243160,
    color 0x3189546851a2806590a73a5318737908649873a63a24142609210,
    color 0x31481364509457979838567a27560824998721454763210256130,
    color 0x365923684128a7940a5a97258a6759084586a9322743121046310,
    color 0x5a46643819493805a473948a5768a3092a3895263712210256140],
    share 0x4aa46765237128989a9503467958a2067584853a647581231340120 [(4624, 10), (4672, 2), (5248, 2)],
    share 0x971449a96562a31a4567091574867026348987a29436a2150357210 [],
    share 0x8a787a2613547a683065894593674325907a213a954571210942160 [(4624, 3), (5124, 8), (5152, 6), (5248, 8)],
    branch [
    reject 48,
    reject 48,
    color 0x322a3786a40237540856915937828937a4671923a751140941250,
    reject 80,
    color 0x365758a407632a3390a1773815964925a41729585718214208430],
    branch [
    reject 144,
    reject 144,
    color 0x8a546475690262a08497129343947685a6593a717412310315620,
    reject 176,
    color 0x964274a56138538860775932a80a6975458719249a13210254130],
    share 0x53689a9514a27a75384a064738694056387a6372549671120243510 [(5152, 7)],
    share 0x9a74a82793a84573309658819764618a30755371264432120651290 [(5124, 1), (5152, 9), (5248, 9)],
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
private theorem certify672_2084_2320 : Classical.choose (branch_goal 4 [672, 2084, 2320]) :=
  from_hybrid_tree 4 [672, 2084, 2320] treecertify672_2084_2320 (by decide +kernel)

private def treecertify672_2084_2368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    reject 15,
    reject 15,
    branch [
    reject 0,
    color 0x8a5253349676a40275a47968257469081a9813467612130145320,
    color 0x47530966898a1249067352485a68650a951a34985611232340120,
    color 0x85827a7a45a944506984981656025837a671a8234a12916107290,
    color 0x4a7314905a6898a26594773658a38a609a1847535816242903120,
    color 0x435a2667928a945a3066785345047689182594177613120145230,
    color 0x963387325108a5429766547831786350949a1683a64214a059120,
    color 0x3842a579101509a457628a654376735088917a63a741892094120,
    color 0x52520a831476440796848a65148630759a4652936311923980210,
    color 0x572983a03839a24765885a7291763a90419456738924151a04120,
    color 0x657083894a576a410365886497a49067557283494622131350210,
    color 0x25a904764364347695889561a3a685904574a8935611272370210,
    color 0x4a31666770424379a5674a58959873a0223519a88718212503160,
    color 0x4a77394a60529563801658913520436a7a9658478511282307410,
    color 0x2550a986347894859762a3825a6768504a647953a912131430120,
    color 0xa77242852440540687973a5969a637058459a6736a13121903210,
    color 0x5675391084a8a624759a4623563195a084a169834521240986120,
    color 0x12607583a319a842675693247893a76054a891633721540549120,
    color 0x95874a1584724539a6027398a38a5697464a17985613212043120],
    reject 0,
    branch [
    reject 96,
    reject 32,
    reject 96,
    reject 96,
    reject 48,
    reject 112,
    color 0x83667544073a347286958792439a5180623a86956791120125340,
    reject 112,
    color 0x6375744505749a503682689358a90364731684a963172128a0120,
    color 0x5a456263790403158949847a39a37480537952a64727121035210,
    color 0xa537856a5870898a630294a176305947876349519814212406520],
    branch [
    reject 128,
    color 0x7a839748581796a4056981649a3305a782981473a712612430260,
    color 0x9aa247672508389765a206384a505934714657837521361804120,
    reject 144,
    color 0x526469a9a83022a89576468924774650315847634771381305120,
    color 0x6a37802a329785946508745a93608359792485a35816121760210,
    color 0xa688045946986945321a73197528576049a52386a612130234810,
    color 0xa78a04565a58636718492293781567804925634a6412130327510,
    color 0x77931680a2a159a528476a6495291a308659a4735826140479120],
    share 0xa67434553259489773206a168972403678957198645651210813420 [(5124, 10), (5152, 9), (5248, 2), (5376, 10)],
    share 0x54958646379656a0132a708518392783a0957258496a74121023410 [(4384, 8), (4672, 7), (4864, 9), (5136, 2)],
    share 0x4384a2769265a956583407a93748506837917a92816671120153240 [(4356, 10), (4384, 10), (4672, 2), (4864, 7), (5152, 4)],
    branch [
    color 0x577235a6282069846a207a324788079561478653a643131904120,
    color 0x529486a610a933425a0a12465405798637a513686812918304920,
    color 0x8336029569a9a2467584586721985430a1a7845354421717a0120,
    color 0x6468a193732909a2846578932a41948065468913a87123a076120,
    color 0x859924619a347405789a369587380a46162847134812120736290,
    color 0x53497103364a9256478463a5767a53408a786153751821280a120,
    color 0x59637090676827a9483513851493968024168372a812145240650,
    color 0x965827a75936934086a38694794a5307182a5749a712121048260,
    color 0xa6337164950a92457683a6849967438051985a637551212093120,
    color 0x67302039a899a428675547823175a3806186a4733725141a40120],
    share 0x35431916774088039a268457684a35853a0797a5143586212a06120 [(5136, 2)],
    share 0x938763a973465789a5430625419a501a87961954837451242a01820 [(4672, 6)],
    share 0x697275548924658506a734398a5614802a971369872482131a30150 [(4672, 7), (5124, 6)],
    branch [
    reject 48,
    reject 48,
    reject 48,
    reject 80,
    color 0x6403707431a399a2684575739a87a6904917a8534315212a50120],
    branch [
    reject 144,
    reject 144,
    reject 144,
    reject 176,
    color 0x969456518a68aa0536952789334a89026a7623487821410312450],
    share 0x439387671957a528046a7323a48956043a977a19365861212504120 [(5152, 10)],
    share 0x594627860a137a9a287546a7463274653809158a793a61210395120 [(5124, 4), (5248, 8)],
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
private theorem certify672_2084_2368 : Classical.choose (branch_goal 4 [672, 2084, 2368]) :=
  from_hybrid_tree 4 [672, 2084, 2368] treecertify672_2084_2368 (by decide +kernel)

private def treecertify672_2084_2816 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    reject 15,
    reject 15,
    branch [
    reject 0,
    color 0xa46335823719047958017896428a904634827963831617204a210,
    color 0x32706987244695a1948629651385867047589a138612130435720,
    color 0x92725a463838446807959147640763958a4862736811520395210,
    color 0x41a198257439524586a073498a20a839686491a38a76210736120,
    color 0x678226143853a479508a6975190573a64524a7634719120869210,
    color 0x653073469428a5649277258a371395804a786913a912160875120,
    color 0x3a494625937a0279680148952a6687054143879a5a15231068320,
    color 0x9203852164a45458907859a7673a859647946a834a11320673210,
    color 0xa77619035858a456729329a7631a8960496a1483462217083a120,
    color 0x84795096728396a548058417929068473473a261a713215103250,
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    color 0x28749a564066538470959a438960738a2a6891723612315402150],
    reject 0,
    branch [
    reject 96,
    reject 32,
    reject 96,
    reject 96,
    reject 96,
    reject 48,
    reject 96,
    reject 112,
    reject 112,
    color 0x46a867302547959861a5478961604987319236844723125301250,
    color 0x55746a946580883475028317589062314814926a4312273701650],
    branch [
    reject 128,
    color 0x3a69486687455481039a6246a3178024952179a87421530132560,
    color 0x67922a3390580768549a257862943670a16754835931154a06120,
    reject 144,
    color 0x6649342385a65a8a965037458964a0983583a1247512210314260,
    color 0x74947a083a7653918025459184697846a836597a5121231630720,
    color 0xa163851603284a928574673952a5a14066981a5336982304a9120,
    color 0x9547530486673356271988759a2a19803284375a7812640321460],
    share 0x45252681783099a64097583547a137a945689482653791120634210 [(4612, 10), (5152, 10)],
    branch [
    reject 32,
    reject 32,
    reject 32,
    reject 32,
    color 0x86a224931569495760a82a437650a674918564734321783580120,
    reject 64,
    color 0x575962648a20793160875a465397539a832875a48741123041260,
    color 0xa548748905659342658a0943a7878a3963a196477312213062150,
    reject 64],
    branch [
    reject 128,
    reject 128,
    reject 128,
    reject 48,
    color 0x344aa9851667292054a8472a9509647836a879437521315103620,
    reject 160,
    color 0x432562a376906569480a48713437085a698742a36781125034210,
    color 0x554049938a635a649018a21793a97658446a52837812120234510,
    reject 160],
    branch [
    color 0x8a707487393989624a05758396230a1871578463a962251650120,
    color 0x3856475a79625954803984517406a987349713867612210134250,
    color 0x436892a57673714980a6357915983026aa2764957521145043210,
    reject 48,
    reject 144,
    color 0x7645936a875483a640719812a9759608397685127812320213540,
    color 0x4545a6907663773085974298138697a45a9843527512120234610,
    color 0x938643147059a264758a97582581a69037a18693681227059a120,
    color 0x552a98a66353a0294576345794760938297184a67621810432150],
    share 0x7a588194751626473906a482279a386870541946a57a41230359120 [(4672, 4), (5248, 9)],
    share 0x23395184501a77a3876295185a6465743802657438a871290462310 [(4612, 10), (5152, 10)],
    share 0xa652389613a0758a4765297894564865190a19768a37514720a4120 [(5248, 9)],
    share 0x654a5643087794248791652a5946a3962507763892a97121310a340 [(5124, 3), (5136, 8)],
    branch [
    reject 48,
    reject 48,
    reject 48,
    reject 48,
    reject 80],
    branch [
    reject 144,
    reject 144,
    reject 144,
    reject 144,
    reject 176],
    share 0x163075a34916528a29645786a273a94736057a5681397218038a120 [(5124, 1), (5152, 5)],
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
private theorem certify672_2084_2816 : Classical.choose (branch_goal 4 [672, 2084, 2816]) :=
  from_hybrid_tree 4 [672, 2084, 2816] treecertify672_2084_2816 (by decide +kernel)

private def treecertify672_2084_3328 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    reject 0,
    branch [
    reject 96,
    reject 32,
    reject 96,
    reject 96,
    reject 96,
    reject 15,
    reject 15,
    reject 96,
    reject 15,
    reject 15,
    reject 15],
    branch [
    reject 128,
    color 0x4572382489a1659a98607345a687a0539a3895247512610143260,
    color 0x8450526976a84380749252954369a8067586347a9421131370120,
    reject 15,
    color 0x7392548963308683754096538742076a998475625621151402130,
    reject 15,
    reject 15,
    reject 15],
    branch [
    reject 32,
    color 0x53894793046863858736261532976590815a27497621410215430,
    color 0x64899a894276730a64956173a7a30258437a1825a581215130260,
    reject 15,
    color 0x385783740265149a5634389674097358125319477521620148260,
    reject 15,
    reject 15,
    reject 15],
    branch [
    reject 32,
    reject 32,
    reject 32,
    reject 32,
    reject 32,
    reject 32,
    reject 32,
    reject 32,
    color 0x3847377609a6971598423351842846307423657a9412251058610],
    branch [
    reject 128,
    reject 128,
    reject 128,
    reject 15,
    reject 128,
    reject 128,
    reject 128,
    reject 128,
    color 0x759368460a43a3584977963855a289704917458a8712210452130],
    share 0x5496757243079a270689a4a514723824a9562a96531841310126370 [(4384, 10), (5152, 5)],
    share 0x352648aa608799647493521a59a1378765042a97456652130432810 [(4672, 8), (5136, 7)],
    branch [
    reject 15,
    reject 15,
    reject 15,
    color 0x7a2a8321a894448560913675a906a537424796534661521907210,
    color 0x42a694734876950926887615285603974785a1345821315170320,
    color 0x518365723a3164869075748198097645364279539721920358210],
    branch [
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    color 0x73962346080a97264588527a31483a70954891733824151a59120,
    color 0x95a75183609a95476283895478413970a7654913641426208a120],
    branch [
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    color 0x7956574a9842a038796569127a68740534a396515731212103420],
    reject 15,
    reject 15,
    reject 15,
    branch [
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    color 0x846290a3302a38271464687194796850317368498621515307520],
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    reject 15]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_2084_3328 : Classical.choose (branch_goal 4 [672, 2084, 3328]) :=
  from_hybrid_tree 4 [672, 2084, 3328] treecertify672_2084_3328 (by decide +kernel)

private def treecertify672_2084_4144 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    reject 96,
    reject 32,
    reject 96,
    reject 96,
    reject 96,
    reject 15,
    reject 15,
    reject 96,
    reject 15,
    reject 15,
    reject 15,
    reject 96]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_2084_4144 : Classical.choose (branch_goal 4 [672, 2084, 4144]) :=
  from_hybrid_tree 4 [672, 2084, 4144] treecertify672_2084_4144 (by decide +kernel)

private def treecertify672_2084_4164 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    reject 128,
    branch [
    color 0x1298a68a048a23337056934569843078128791543761521540260,
    color 0x24a58294059a54739758a583176a3670469a21846731210143250],
    branch [
    reject 15,
    reject 15,
    color 0x36a16849a2354420758698392455079a615468a38672181907120],
    reject 15,
    branch [
    reject 15,
    reject 15,
    color 0x1487a9a835532425709689357260963a445167a3752a171640120],
    reject 15,
    reject 15,
    reject 15,
    branch [
    ]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_2084_4164 : Classical.choose (branch_goal 4 [672, 2084, 4164]) :=
  from_hybrid_tree 4 [672, 2084, 4164] treecertify672_2084_4164 (by decide +kernel)

private def treecertify672_2084_4176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    reject 32,
    branch [
    color 0x536812538a24793407569389a6440738595a28638776121a40210,
    color 0x9873742a23694a545607935148609348742915839562110187260],
    branch [
    reject 15,
    reject 15,
    color 0x776513a29846340263a5124a64608957389713455329115407920],
    reject 15,
    branch [
    reject 15,
    reject 15,
    color 0x2a8376a49286434705a165a824097856351643983492113810920],
    reject 15,
    reject 15,
    reject 15,
    branch [
    ]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_2084_4176 : Classical.choose (branch_goal 4 [672, 2084, 4176]) :=
  from_hybrid_tree 4 [672, 2084, 4176] treecertify672_2084_4176 (by decide +kernel)

private def treecertify672_2084_4228 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    reject 32,
    reject 32,
    reject 32,
    reject 32,
    reject 32,
    reject 32,
    reject 32,
    reject 32,
    reject 32,
    reject 32]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_2084_4228 : Classical.choose (branch_goal 4 [672, 2084, 4228]) :=
  from_hybrid_tree 4 [672, 2084, 4228] treecertify672_2084_4228 (by decide +kernel)

private def treecertify672_2084_4240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    reject 128,
    reject 128,
    reject 128,
    reject 15,
    reject 128,
    reject 128,
    reject 128,
    reject 128,
    reject 128,
    reject 128]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_2084_4240 : Classical.choose (branch_goal 4 [672, 2084, 4240]) :=
  from_hybrid_tree 4 [672, 2084, 4240] treecertify672_2084_4240 (by decide +kernel)

private def treecertify672_2084_4288 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    branch [
    reject 15,
    color 0x46836427901859a759a23a3795857860419567247582310214630,
    color 0x56340963184324260785a2859a6a507931a8795359912817a0120],
    branch [
    reject 15,
    color 0xa4946284507953729564a7689a483760553a21676721310152340,
    color 0x2489a2544038635a87265719a58749603765a1496731210135420],
    branch [
    reject 15,
    reject 15,
    color 0xaa618290743924275086a674a59064a9354a71636417251950120,
    color 0x71a613458a420308795984a764875906339781a48929612603120],
    reject 15,
    reject 15,
    branch [
    color 0x564a7997207388319654a639a1275860445718624a21314025730,
    color 0x6981722837830563a4747a852478596035194a685a92115069120,
    color 0x45927331a06a8574629a4798347931605985471396815a2084120],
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
private theorem certify672_2084_4288 : Classical.choose (branch_goal 4 [672, 2084, 4288]) :=
  from_hybrid_tree 4 [672, 2084, 4288] treecertify672_2084_4288 (by decide +kernel)

private def treecertify672_2084_4356 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    reject 15,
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
private theorem certify672_2084_4356 : Classical.choose (branch_goal 4 [672, 2084, 4356]) :=
  from_hybrid_tree 4 [672, 2084, 4356] treecertify672_2084_4356 (by decide +kernel)

private def treecertify672_2084_4368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    reject 15,
    reject 15,
    reject 15,
    branch [
    ],
    branch [
    ],
    branch [
    ]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_2084_4368 : Classical.choose (branch_goal 4 [672, 2084, 4368]) :=
  from_hybrid_tree 4 [672, 2084, 4368] treecertify672_2084_4368 (by decide +kernel)

private def treecertify672_2084_4384 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    branch [
    ],
    branch [
    ]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_2084_4384 : Classical.choose (branch_goal 4 [672, 2084, 4384]) :=
  from_hybrid_tree 4 [672, 2084, 4384] treecertify672_2084_4384 (by decide +kernel)

private def treecertify672_2084_4416 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    branch [
    ]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_2084_4416 : Classical.choose (branch_goal 4 [672, 2084, 4416]) :=
  from_hybrid_tree 4 [672, 2084, 4416] treecertify672_2084_4416 (by decide +kernel)

private def treecertify672_2084_4864 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    branch [
    ]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_2084_4864 : Classical.choose (branch_goal 4 [672, 2084, 4864]) :=
  from_hybrid_tree 4 [672, 2084, 4864] treecertify672_2084_4864 (by decide +kernel)

private def treecertify672_2084_5376 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_2084_5376 : Classical.choose (branch_goal 4 [672, 2084, 5376]) :=
  from_hybrid_tree 4 [672, 2084, 5376] treecertify672_2084_5376 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_2084 : Classical.choose (branch_goal 5 [672, 2084]) := by
  apply from_cover_goal 4 [672, 2084] [2128, 2192, 2240, 2320, 2368, 2816, 3328, 4144, 4164, 4176, 4228, 4240, 4288, 4356, 4368, 4384, 4416, 4864, 5376] [0, 0, 0, 0, 0, 16, 16, 0, 16, 16, 16, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 16, 16, 0, 16, 16, 16, 16, 16, 0]
  · decide +kernel
  · apply (Classical.choose_spec (cover_goal 4 [672, 2084] [2128, 2192, 2240, 2320, 2368, 2816, 3328, 4144, 4164, 4176, 4228, 4240, 4288, 4356, 4368, 4384, 4416, 4864, 5376])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_goal 4 [672, 2084, 2128])).mp certify672_2084_2128 ht
    · exact (Classical.choose_spec (branch_goal 4 [672, 2084, 2192])).mp certify672_2084_2192 ht
    · exact (Classical.choose_spec (branch_goal 4 [672, 2084, 2240])).mp certify672_2084_2240 ht
    · exact (Classical.choose_spec (branch_goal 4 [672, 2084, 2320])).mp certify672_2084_2320 ht
    · exact (Classical.choose_spec (branch_goal 4 [672, 2084, 2368])).mp certify672_2084_2368 ht
    · exact (Classical.choose_spec (branch_goal 4 [672, 2084, 2816])).mp certify672_2084_2816 ht
    · exact (Classical.choose_spec (branch_goal 4 [672, 2084, 3328])).mp certify672_2084_3328 ht
    · exact (Classical.choose_spec (branch_goal 4 [672, 2084, 4144])).mp certify672_2084_4144 ht
    · exact (Classical.choose_spec (branch_goal 4 [672, 2084, 4164])).mp certify672_2084_4164 ht
    · exact (Classical.choose_spec (branch_goal 4 [672, 2084, 4176])).mp certify672_2084_4176 ht
    · exact (Classical.choose_spec (branch_goal 4 [672, 2084, 4228])).mp certify672_2084_4228 ht
    · exact (Classical.choose_spec (branch_goal 4 [672, 2084, 4240])).mp certify672_2084_4240 ht
    · exact (Classical.choose_spec (branch_goal 4 [672, 2084, 4288])).mp certify672_2084_4288 ht
    · exact (Classical.choose_spec (branch_goal 4 [672, 2084, 4356])).mp certify672_2084_4356 ht
    · exact (Classical.choose_spec (branch_goal 4 [672, 2084, 4368])).mp certify672_2084_4368 ht
    · exact (Classical.choose_spec (branch_goal 4 [672, 2084, 4384])).mp certify672_2084_4384 ht
    · exact (Classical.choose_spec (branch_goal 4 [672, 2084, 4416])).mp certify672_2084_4416 ht
    · exact (Classical.choose_spec (branch_goal 4 [672, 2084, 4864])).mp certify672_2084_4864 ht
    · exact (Classical.choose_spec (branch_goal 4 [672, 2084, 5376])).mp certify672_2084_5376 ht

private def treecertify672_2116 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    reject 31,
    branch [
    branch [
    reject 0,
    reject 0,
    reject 0,
    color 0x8649a33572706a565075978a65418a092386459a4611232018370,
    reject 32,
    reject 32,
    color 0x9a526482580534893a7a1867930759864769a4258914120376210,
    color 0x67456854a05912857a68989a265a8760431792a43611233204150,
    color 0x69a35a81283a930824a5264784708596391476358612916405120,
    color 0x89598245706764671904178256045728936498a55611233204310,
    reject 48,
    reject 48,
    color 0x7629361836950415a096a57813597086427a54638514822047210,
    color 0xa50245947a6851738596a91373984760224198a67663210132450,
    color 0x64368a5748376802a530952a817a4067927549a87613121025430,
    color 0x28903a32359a68405437a14254965078335698a75a16211480620,
    color 0xa547914668925687309246a37903a86414835a123653120124570,
    color 0x7a531697823342a94054269a849307681849a671a912750581320,
    color 0x843954786a32459a70657864aa605278975682944613211205130],
    reject 127,
    reject 0,
    reject 0,
    reject 0,
    share 0x4aa4139681784087900756857264760542895687a149632132a5130 [(4356, 5), (4612, 10), (4864, 1)],
    reject 32,
    reject 32,
    branch [
    reject 127,
    color 0x9324a9565806764703823846538a62057165843a8747211032190,
    reject 48,
    reject 48,
    color 0x135768a987451843906683a79907a32549a415874762210253160,
    color 0x6a892447a076a05486937973518968204428a6958912151504270,
    color 0x553109628a78436749aa68149a783950292a75184763210152360,
    color 0x36485a62789529a74036578417930586a82673955741120136240,
    color 0x5a376109474819a43859568a35768490248a95264732210256130],
    reject 127,
    reject 127,
    branch [
    reject 48,
    reject 48,
    color 0xa898264501a582694087a3651875970649a72645a513123709230,
    reject 127,
    color 0x74a4563897146a085475274611630a59836875a27523120128340,
    reject 127],
    reject 48,
    reject 48,
    share 0x23635815684a9476a97402a9781570a9318442a9683475120123650 [(5248, 6)],
    reject 127,
    branch [
    ],
    reject 127,
    branch [
    ],
    branch [
    ],
    reject 127,
    reject 127],
    branch [
    reject 15,
    reject 15,
    branch [
    reject 0,
    reject 0,
    reject 0,
    color 0x5a8481697a583903642a6923136508974492a8759a11520236810,
    reject 32,
    reject 32,
    color 0x764103319458a42596727854398a7310665478935321258960120,
    color 0x5479869036874a81972438639726578047125a968913520241530,
    color 0x79328389630a046097887954363408751a1475634811522561290,
    color 0x275066697843491708a5893414708956aa4283655611322340210,
    reject 48,
    reject 48,
    color 0x715036193189a2748655a72894a81970664857a383242509a4120,
    color 0x297790284a86a4851701438658906a43263495124813216503970,
    color 0x859275471696574935a0884a65790746346318922613122043150,
    color 0x36a9468015a5640687975896a4a9710534a259737a13122803260,
    color 0x9227a37a6026a5439822148564856790367859315614510314720,
    color 0x857606614539a824756935284354981064185973a921279730120,
    color 0x85263790a469453876a46a3592a47950897654825612311042130],
    reject 0,
    reject 0,
    reject 0,
    share 0x4a74a98631654827752043216a35306578948a3594656112032a810 [(4356, 10), (4864, 7), (5376, 9)],
    reject 32,
    reject 32,
    share 0x65592947238691867104a3831a95306798544736529731a20a84210 [(4864, 2), (5152, 6)],
    share 0x67350178315a924a9a267548825a731746099841673a98239460120 [(5136, 2), (5184, 5)],
    share 0xa324565968037439a27890154a2797083a464937685471211805320 [(5124, 7), (5184, 10), (5248, 6)],
    share 0x877390360a41459a2564784957636314a7081875963542152680120 [(4612, 1)],
    reject 48,
    reject 48,
    branch [
    reject 48,
    reject 144,
    color 0x467a8453542a37169056a98736950a4828956a725713210216430,
    color 0xa9564883669360a79147194a54280a35646839a27412177320810,
    color 0x3a3589076653725a498765a894a86720387934167612410423150],
    share 0x9648437605981259416273a6352735976804174936aa72510314820 [(5152, 9), (5248, 7)],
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
    ]],
    reject 15,
    branch [
    reject 15,
    reject 15,
    branch [
    reject 0,
    reject 0,
    reject 0,
    color 0x6872440939a354596808415673068a4799547a635911322708210,
    reject 32,
    reject 32,
    color 0x3680a9773169a472865245a38573a490665974a3a719182830120,
    color 0x286643a8775a93491a56049785354968a862a9475611322041230,
    color 0x93367489a46824698077485312067935a5761293a312510145280,
    color 0x23a768592675a34067867514a806742934863a91a715210183250,
    color 0xa30668a139a9a2568748749368369170a1a749837627142430120,
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    color 0x918645775a63a501924354691598043674685397a428712130820],
    reject 0,
    reject 0,
    reject 0,
    branch [
    reject 32,
    reject 32,
    reject 96,
    reject 48,
    reject 48,
    reject 112,
    color 0x45a9a5867432861903774193530a7894287324a51962211340860,
    color 0x9a73058769785a63084a4293654032a9839854213812611240560],
    reject 32,
    reject 32,
    branch [
    reject 32,
    reject 128,
    color 0x6190a941543a925647873a56275691a048746a535712230a39120,
    reject 48,
    reject 48,
    color 0x45175189081639a28467557a3421574069a6857378a223039a120,
    color 0x5589380372836495780741a69a203546848a62733719211605290,
    color 0x54606789342a92648759273a89a784306681a5935812a10396120,
    color 0x669a486485a358741967496a359a84201213859a7412230351260],
    branch [
    reject 32,
    color 0x5a07428539862824096a734697596035818756433524311780120,
    reject 64,
    reject 64,
    color 0x6538470237309a92875649a5678a6910357814a33714182405120,
    reject 64],
    branch [
    reject 48,
    color 0x8959a723635428342a01298564098576365738a95371611a09720,
    reject 80,
    reject 160,
    color 0x6645871894716298a053451793097684287946237421350523610,
    reject 160],
    share 0x83a9256457696a94267a03748139709534824537a81371210142560 [(4612, 10), (4624, 6), (5184, 5), (5248, 6)],
    share 0x5a443708958426963058a77284696170934a95764a2791321620180 [(5124, 5), (5152, 2)],
    reject 48,
    reject 48,
    branch [
    reject 48,
    reject 144,
    color 0x358321a09739a4825767a64397931840557964134921460675120,
    color 0x97a809a42819a48267539652a31a596086481593a721340543120,
    color 0x3a270a987629a287465a9865379365a0446581933912481504120],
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
    ]],
    reject 15,
    reject 15,
    reject 15,
    branch [
    reject 0,
    reject 0,
    reject 0,
    branch [
    reject 32,
    reject 32,
    reject 96,
    reject 15,
    reject 96,
    reject 15,
    reject 15,
    reject 15],
    reject 32,
    reject 32,
    branch [
    reject 32,
    reject 128,
    color 0x384a540356993a6817462498aa89725037598a324716210132560,
    reject 15,
    reject 15,
    color 0x76198306835a9458762526a473a94610867981a34a12274039120,
    reject 48,
    reject 144,
    color 0x5428560a5677396428a41a732a736150957986316784120231540],
    branch [
    reject 15,
    reject 15,
    reject 32,
    reject 32,
    color 0x58167930284369a62748579a862861903a795413a614250437120,
    reject 32],
    branch [
    reject 15,
    reject 15,
    reject 15,
    reject 128,
    color 0x980793430317549568083957a406a897127819438351622146250,
    reject 128],
    branch [
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    color 0x752493038209a5472686387596895a30498617535321416a04120,
    color 0x681597456938305792a47a3865630a8498a943163614212980120],
    branch [
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    color 0x619804975129a5267849354284853690aa871563892147a703120],
    reject 15,
    reject 15,
    reject 15,
    branch [
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    color 0x65804a9749193a28756483a754879630271623846715210342150],
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    reject 15],
    reject 0,
    reject 0,
    reject 0,
    branch [
    reject 32,
    reject 32,
    reject 96,
    reject 15,
    reject 96,
    reject 15,
    reject 15,
    reject 15,
    reject 96],
    reject 32,
    reject 32,
    branch [
    reject 32,
    reject 128,
    branch [
    reject 15,
    reject 15,
    reject 48,
    reject 144],
    reject 15,
    reject 15,
    branch [
    reject 48,
    reject 144,
    color 0x892441650a365928a7476924545869703a4789139721310358120],
    reject 48,
    reject 144,
    branch [
    ],
    branch [
    ]],
    branch [
    reject 15,
    reject 15,
    reject 32,
    reject 32,
    reject 32,
    reject 32],
    branch [
    reject 15,
    reject 15,
    reject 15,
    reject 128,
    reject 128,
    reject 128],
    branch [
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    branch [
    ],
    branch [
    ]],
    branch [
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    branch [
    ]],
    reject 15,
    reject 15,
    reject 15,
    branch [
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    branch [
    ]],
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    branch [
    ]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_2116 : Classical.choose (branch_goal 5 [672, 2116]) :=
  from_hybrid_tree 5 [672, 2116] treecertify672_2116 (by decide +kernel)

private def treecertify672_2240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    reject 31,
    reject 31,
    branch [
    reject 15,
    reject 15,
    reject 47,
    reject 47,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 31,
    reject 31,
    branch [
    reject 16,
    reject 16,
    reject 48,
    reject 48,
    color 0x8a6a0507975382a464269859a147658036358a798921421530120,
    reject 31],
    reject 16,
    reject 16,
    branch [
    reject 16,
    reject 16,
    color 0x7645889309a472658a26794756a3149081594a7354211230a6120,
    color 0x567897342a4326087a825498347019a561457a693761123045120,
    color 0xa39390a67a9264578473289963587410a64789534712210863120],
    reject 31,
    reject 48,
    reject 48,
    branch [
    ],
    branch [
    ],
    reject 31,
    reject 31],
    reject 15,
    reject 15,
    branch [
    reject 47,
    reject 47,
    branch [
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 32,
    reject 32,
    color 0x3447882909a16754871a359a893527406578a6235716210a63210,
    color 0x15a7953a39a278564697385473856910a76481938928142407120,
    reject 16,
    reject 16,
    reject 47,
    reject 47,
    reject 47,
    reject 47,
    reject 47,
    reject 47],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 32,
    reject 32,
    branch [
    reject 16,
    reject 16,
    color 0x94852608aa91876453198a66374a98205562a7437a21517049210,
    reject 48,
    reject 48,
    color 0xa805378479643705a5468324980a1652765294186513126240130,
    color 0x55a903763a9265847649728378145690a1a69543644121093a120],
    branch [
    reject 16,
    reject 16,
    reject 48,
    reject 48,
    color 0x794430a63a924567853974a34a561970897a51437a12182805120,
    color 0x680236573a945687296428a5a1479680387965439731241a50120],
    reject 16,
    reject 16,
    branch [
    reject 16,
    reject 16,
    reject 16,
    color 0x76803231a9a284765945278345718960aa5718938641250394120,
    color 0x77a808526a2685941314569645983a7029a785435612310423710],
    reject 48,
    reject 48,
    branch [
    ],
    branch [
    ],
    branch [
    ],
    branch [
    ]],
    reject 47,
    reject 47,
    reject 47,
    branch [
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 32,
    reject 32,
    branch [
    reject 16,
    reject 16,
    reject 16,
    reject 32,
    reject 32,
    color 0x945632061589762345694a2a981456703431958a437321a079120,
    reject 32],
    branch [
    reject 16,
    reject 16,
    reject 48,
    reject 48,
    color 0x89020378a657a18948175699a62874503946a2737615216590210,
    color 0x526a949708713495a9a75689a64587203479325676213410a3210],
    reject 16,
    reject 16,
    branch [
    reject 16,
    reject 16,
    reject 16,
    reject 16],
    branch [
    reject 48,
    reject 48,
    reject 48,
    reject 64,
    reject 64],
    reject 48,
    reject 48,
    branch [
    ],
    branch [
    ],
    branch [
    ]],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 32,
    reject 32,
    branch [
    reject 16,
    reject 16,
    reject 16,
    reject 32,
    reject 32,
    reject 32,
    reject 32],
    branch [
    reject 16,
    reject 16,
    reject 48,
    reject 48,
    reject 48,
    reject 80],
    reject 16,
    reject 16,
    branch [
    reject 16,
    reject 16,
    reject 16,
    reject 16,
    reject 16],
    branch [
    reject 48,
    reject 48,
    reject 48,
    reject 64,
    reject 64],
    reject 48,
    reject 48,
    reject 48,
    branch [
    ],
    branch [
    ],
    branch [
    ]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_2240 : Classical.choose (branch_goal 5 [672, 2240]) :=
  from_hybrid_tree 5 [672, 2240] treecertify672_2240 (by decide +kernel)

private def treecertify672_2368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (branch : List α → α) : α :=
  branch [
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    reject 15,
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
    reject 16,
    reject 16,
    reject 16,
    reject 31,
    reject 16,
    reject 16,
    reject 16,
    branch [
    ],
    reject 31,
    reject 31]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672_2368 : Classical.choose (branch_goal 5 [672, 2368]) :=
  from_hybrid_tree 5 [672, 2368] treecertify672_2368 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify672 : Classical.choose (branch_goal 6 [672]) := by
  apply from_cover_goal 5 [672] [832, 1344, 2068, 2084, 2116, 2240, 2368] [4, 4, 4, 4, 0, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 16, 12, 12, 12, 12, 32, 0, 0, 0, 96, 0, 96, 32, 32, 0, 32, 32, 32, 0, 16, 16, 16, 32, 16, 16, 16, 16, 16, 32, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  · decide +kernel
  · apply (Classical.choose_spec (cover_goal 5 [672] [832, 1344, 2068, 2084, 2116, 2240, 2368])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_goal 5 [672, 832])).mp certify672_832 ht
    · exact (Classical.choose_spec (branch_goal 5 [672, 1344])).mp certify672_1344 ht
    · exact (Classical.choose_spec (branch_goal 5 [672, 2068])).mp certify672_2068 ht
    · exact (Classical.choose_spec (branch_goal 5 [672, 2084])).mp certify672_2084 ht
    · exact (Classical.choose_spec (branch_goal 5 [672, 2116])).mp certify672_2116 ht
    · exact (Classical.choose_spec (branch_goal 5 [672, 2240])).mp certify672_2240 ht
    · exact (Classical.choose_spec (branch_goal 5 [672, 2368])).mp certify672_2368 ht

private theorem checked : E19OutsideTailCombined0.H1 := by
  apply (Classical.choose_spec (cover_goal 6 [] [672])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact (Classical.choose_spec (branch_goal 6 [672])).mp certify672 ht

end E19OutsideTailCombined1

namespace E19OutsideTailCombined2

/- Verify a bounded group of two-intersection outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree

private def treecertify2084_2128 (α : Type) (reject color : Nat → α)
    (branch : List α → α) : α :=
  branch [
    branch [
    branch [
    reject 0,
    color 0x4a90205a74139675629617825785a690393856a76511432230410,
    reject 97,
    color 0x385497023a6591094065267a29875068483945a7a912613174320,
    reject 97,
    color 0x3a5387a025067965a72248a654571680979643a86514213104320,
    reject 97,
    reject 11,
    reject 11,
    reject 11,
    reject 11,
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    color 0xa59309619675885a930862a53420a786915867426513241402130,
    reject 11,
    reject 11,
    reject 11,
    reject 11,
    reject 11],
    reject 0,
    branch [
    color 0x74865139589a092486783359a16a6075224763a93641123025410,
    color 0x75614a529847047066398926538182a0739876212645123031450,
    color 0x847a59657506438a1871326a92384960729731a63645231012450,
    color 0x74a5245a8570986903986137462652a0898673512614123031540,
    color 0x24553936829a80757409a8463476a809514657927616132024130,
    reject 15,
    reject 15,
    color 0x639a8742659487057039321a53158a04784657199812216043620,
    reject 15,
    reject 15,
    reject 15,
    color 0x33255645a73a9879038769a83608492a187a29617812165201530],
    reject 97,
    branch [
    color 0x844a5299a1853280a06751a684739708565317945916321746320,
    color 0x647a72aa230994040568739875680349158917235712615148260,
    color 0xa97860356794378684a0118263a093874759a4638612125240510,
    color 0x973540178a9443219067527a618a9758468253746912326580310,
    color 0x86a712769803290407596a93648406a8756812737812513345290,
    color 0x94357a12604329a7a48906317585708648925461a912831047230,
    color 0x14587528a0751693659a036759aa907819a326874626312013250,
    color 0x753456a6938440825076969a82787904134197687812153201350,
    color 0x56a435790a2389a4896506489714078a593185675621213104320,
    color 0x9647a005395432835a876316a89689a0589564a17512421210430,
    color 0x9348a45609579a06829742a7136675809342678a7612513032510],
    reject 97,
    branch [
    color 0x14758a3365097696a475898674559680121387a95624213012340,
    color 0x54959288a13920705781a6459a384506763817544a13621706320,
    color 0x384a721268983561970574a96643097a8a9543787912541065320,
    reject 15,
    reject 15,
    color 0x76a3128a86437457096286a396349078596514a33a12521045120,
    color 0xa4791786a438690735a658a394705896254261788912321205130,
    color 0xa7562338427a8614650977a91659a508494865a3a512813049270,
    color 0x653892a45807437946526a51963759a0471639a87512421016320,
    color 0x669470475829a7a4638853746a981065252863194815123320170,
    color 0x95427347a568943180a2358976540987189716457512623031620],
    reject 97,
    branch [
    reject 15,
    reject 15,
    reject 15,
    color 0x359534136280694a887a5a943577659088a697317521742021640,
    color 0x46562905983798681403553921780567435784193921123740620,
    color 0x74986368576130a549307a245385a408737a81527321162024160,
    color 0x49570a97341358682640782916404a8956a182954656312120370],
    reject 97,
    branch [
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    color 0x4257849607298653a046a924751746a9884651a77631123035120,
    color 0x59435572a698a406857672895a80694314a918628621312103a70],
    reject 97,
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    branch [
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    color 0x458a09145274676a39096725a9306a75471a56944612321503120],
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    branch [
    ]],
    reject 3,
    reject 7,
    reject 3,
    reject 0,
    branch [
    branch [
    reject 2,
    reject 2,
    reject 2,
    reject 2],
    branch [
    color 0x514a987836937a015054279348668a07541695786521362204130,
    color 0x9478a23384a90084556073579867056846a125944821312167230,
    color 0x438255165847a950762892a9861a3697579a43856712314032410,
    reject 7,
    reject 7],
    branch [
    reject 3,
    reject 15,
    color 0x43725486790a560927a2485395639780a1849a756512361034120,
    reject 7,
    reject 7],
    reject 3,
    reject 3,
    reject 15,
    reject 15,
    branch [
    reject 7,
    reject 7,
    color 0x58a198a1964629770563672846034a5899a813548625321430120],
    reject 3,
    reject 7,
    reject 7,
    reject 7,
    reject 3],
    reject 97,
    branch [
    branch [
    reject 32,
    reject 32,
    reject 7,
    reject 7],
    branch [
    color 0x9a86837217349540a05671924a55640876579234a921312706310,
    color 0x9374a580956716457083928154763084981963a28923112420650,
    reject 7,
    reject 7],
    branch [
    color 0x9365674a15a942980408778954384a79212478a63751621026150,
    color 0x7a2480904567398429a3767324143780598163459752116150820,
    reject 7,
    reject 7],
    branch [
    reject 113,
    reject 113,
    color 0x3648571a13609623a87904916789708a225984711754321025360],
    branch [
    reject 7,
    color 0x79781238a645230465078a4613537509848a62936491216097210,
    color 0x73499509625416353607845863904379191728544527812810260],
    branch [
    reject 7,
    reject 7,
    color 0x36544685a097a016259a881739549830693658478712712026410],
    branch [
    reject 7,
    reject 7,
    reject 7],
    reject 7,
    reject 7,
    reject 7,
    reject 7],
    reject 97,
    branch [
    reject 3,
    reject 3,
    branch [
    reject 15,
    reject 15,
    reject 7,
    reject 7],
    reject 15,
    reject 15,
    branch [
    reject 7,
    reject 7,
    color 0x5634465768920831a0647831a4285a0798a71534a713721024560],
    branch [
    reject 7,
    reject 7,
    reject 7],
    reject 7,
    reject 7,
    reject 7,
    reject 7],
    reject 97,
    reject 3,
    reject 3,
    reject 3,
    reject 3,
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    branch [
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    branch [
    ]],
    reject 3,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 3]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2084_2128 : Classical.choose (branch_goal 5 [2084, 2128]) :=
  from_color_tree 5 [2084, 2128] treecertify2084_2128 (by decide +kernel)

private def treecertify2084_2192_2368 (α : Type) (reject color : Nat → α)
    (branch : List α → α) : α :=
  branch [
    reject 0,
    branch [
    reject 2,
    color 0x9534638a182954650670a15786a8a905372a64895641132023410,
    color 0x35945a72a86058690146247a9a436507878345a64612231103520,
    color 0x788195312964a4a68074326a957506784a9341565612253370120,
    color 0x84559471aa36057a4690721764976594aa3295684621123032510,
    color 0x36967480a5716a94308251437490326a8a2964859a12215850610,
    color 0x5458679a13739a80694a834676704a85284129674612231205130,
    color 0x8a4531243590384207a793612a4867035974a6515816251607420,
    reject 7,
    reject 7,
    reject 7,
    reject 7],
    branch [
    color 0xa48563786935509402a76298a676a57847413a855621213104320,
    color 0xa415846795027389403766a738516a58997186a55624312201430,
    color 0x6889a3924156025a408365143973a679896284374312714708210,
    color 0x32a5634799606a70857844281a9841a07189375a7512463021360,
    color 0x526342a871033a94056786894a77a1693a4756236712815904280,
    color 0x23aa955608907368731a4146398498702a2741594915421802530,
    color 0x7455817a699087348390a39248590457a648a1255612321204130,
    reject 7,
    reject 7,
    reject 7,
    reject 7],
    branch [
    reject 127,
    color 0x84755a354096608786a3628a4691478051a924754612132205130,
    color 0x65847030749aa359483a72a4918968507a2567144612312120530,
    color 0x24a551367798a308297167a45194650a838a42658646312021370,
    color 0x3a88475896a4a73915064953286056784142a9877412132205130,
    color 0x9458a670912557673082713844305a7966a489323616312820510,
    color 0x6454375a6998067985479a28530a8457613284a68612132203190,
    color 0xa45573a17456390890a7185249264807a9876a214626321018350,
    reject 7,
    reject 7,
    reject 7,
    reject 7],
    reject 127,
    branch [
    reject 127,
    reject 127,
    color 0xa4587216694087076358a294835597a06386a5195614123032140,
    reject 127,
    color 0x4956170458784a30876a356417290564882a73595a12213630210,
    reject 127,
    reject 7,
    reject 7,
    reject 7,
    reject 7],
    branch [
    reject 127,
    reject 127,
    color 0x596a07a915623873a45412589a208769334567829212314840610,
    color 0x96931275a47435a83049657a369068754267458aa712812890230,
    color 0x847790033592456a69779a268a683740556147385621251180320,
    color 0x342468a5897206247099a361851309a8756987a17812536013520,
    color 0x64573908316878a759084261959068a4753947a67612312204310,
    reject 7,
    reject 7,
    reject 7,
    reject 7],
    reject 127,
    reject 127,
    reject 127,
    branch [
    reject 48,
    color 0x4568756493106a97235487812659085a45947826a612213037910,
    color 0xa63955290760a184682a771846987690a576a8497812415402510,
    color 0x465897493a6580436578212687974960534165797821213031420,
    color 0x63a3974082624585a6830894a73435691312459778129175012a0],
    reject 127,
    branch [
    reject 7,
    reject 7,
    color 0x863a56938a024560148124569459610a83a871697121923405320,
    color 0x45823aa760967914058a74185658794a262983a77631123052310,
    color 0xa6568752a370949360838941a364809a249a58327312415026510],
    branch [
    reject 7,
    reject 7,
    reject 7,
    reject 135,
    color 0x7a0a0187948563967425498678674390229641a84612351320150],
    reject 127,
    reject 127,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2084_2192_2368 : Classical.choose (branch_goal 4 [2084, 2192, 2368]) :=
  from_color_tree 4 [2084, 2192, 2368] treecertify2084_2192_2368 (by decide +kernel)

private def treecertify2084_2192_2624_3328 (α : Type) (reject color : Nat → α)
    (branch : List α → α) : α :=
  branch [
    reject 0,
    color 0x82a3754948636906750914835579021861a792844912534017230,
    color 0x76583a7639249a59024588512a65078649a648174912413107320,
    color 0x53a98349606a571768021475924709a588a367249a11823054310,
    reject 135,
    color 0x39650329867628a10744a7815480975626739a857511423240310,
    color 0x59838707a3629475960681a372a06458924569816514231104230,
    reject 135,
    reject 135,
    reject 135,
    color 0x545672453609a807695894162738a902596382712512341108340,
    color 0x85a9464027690827256346231a757860478435a1a5119a3301820,
    color 0xa45278589479026076a2685a33576108964a93856511234301420,
    color 0x897456210935aa25680a917685683079492835646514312024310,
    color 0x26a4398a7053298450a3948768702961aa8754964511234601230,
    color 0xa583458a72690349a787a69358957206114276a59513214041230,
    reject 135,
    reject 135,
    reject 135,
    reject 135,
    reject 135]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2084_2192_2624_3328 : Classical.choose (branch_goal 3 [2084, 2192, 2624, 3328]) :=
  from_color_tree 3 [2084, 2192, 2624, 3328] treecertify2084_2192_2624_3328 (by decide +kernel)

private def treecertify2084_2192_2624_4144 (α : Type) (reject color : Nat → α)
    (branch : List α → α) : α :=
  branch [
    reject 2,
    color 0x852a418476378a9506a0925694776908a9326a175614123032140,
    color 0xa4565239a603480579879483a816a470582754969621132015230,
    color 0x7485266879074a0495a8395326869580714935765612213301420,
    color 0x4a37646587419a03580913785586039a227593867312214026410,
    color 0x7aa91634a9238874904766821a550678435874a94821123950310,
    color 0x9485765a3076a9829a5a346257183064987249363621132014750,
    color 0x34784536108694a765995a74152a90746a4693787612213025310,
    color 0x57942a67843704609695883126a48a9079164a83a612213031420,
    color 0x45375149698098a7a606842a16a02348984a52397812315206310,
    color 0x575431584a9740668909a6418629805a3837a6919612231023740,
    color 0xa46739854305a9776a82541686810a7493986a417412253021350]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2084_2192_2624_4144 : Classical.choose (branch_goal 3 [2084, 2192, 2624, 4144]) :=
  from_color_tree 3 [2084, 2192, 2624, 4144] treecertify2084_2192_2624_4144 (by decide +kernel)

private def treecertify2084_2192_2624_4164 (α : Type) (reject color : Nat → α)
    (branch : List α → α) : α :=
  branch [
    color 0x384851aa94309067510946725180596a47843a266a12623275310,
    color 0x3a57596481394270392068361757680a9614a597761245102a430,
    color 0x64753a8198739064059a7768a52a4658958249a65612123204310,
    color 0x8435612a4987750a802691745263876497693a189651312204350,
    color 0x79a84262017439a459087851364043867a8695233412315650210,
    color 0x75a48542074a67036824994168319680a319568a9625312031540,
    color 0x54539871657062a3a840969847390765a7491a86a612321204130,
    color 0x453768659058470234a9683147991470a3a914877312625201560,
    color 0x65a394679a758634560873714694320988a524133421215180260,
    color 0xa247286537380a573a60965934109581a9714865a616124402830,
    color 0x34296536843a072587a067658390a679141397827612514201450]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2084_2192_2624_4164 : Classical.choose (branch_goal 3 [2084, 2192, 2624, 4164]) :=
  from_color_tree 3 [2084, 2192, 2624, 4164] treecertify2084_2192_2624_4164 (by decide +kernel)

private def treecertify2084_2192_2624_4176 (α : Type) (reject color : Nat → α)
    (branch : List α → α) : α :=
  branch [
    color 0x596968470a3541879075642a8756a048325168348a12132320170,
    color 0x95a6478843a06394950a136745270a68915279a67621231018240,
    color 0x3a634549768352890790613759482a05651687347512417021890,
    color 0x37595a614673938480aa2398442980a75876a4297412156025610,
    color 0x153425489a90a94064687687a153a76097a634897625321012350,
    color 0x64487690a1548a597035412875a097643352679a8a12312230610,
    color 0x6aa37942437865008239168a44570986314856a98421571319520,
    color 0xa4534699703574814a978631a7260a58981954679626321012530,
    color 0x8436576310945968268a779186aa27593a5497317912354201480,
    color 0x53790459063865749a87213549356410821864354312712820670,
    color 0x57a435881a4a067047876945334a26058638542a5626231109270,
    color 0x86a33a508756148786039521745076a3897246a57612412203410]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2084_2192_2624_4176 : Classical.choose (branch_goal 3 [2084, 2192, 2624, 4176]) :=
  from_color_tree 3 [2084, 2192, 2624, 4176] treecertify2084_2192_2624_4176 (by decide +kernel)

private def treecertify2084_2192_2624_4228 (α : Type) (reject color : Nat → α)
    (branch : List α → α) : α :=
  branch [
    reject 32,
    color 0x34a527548960758568049a347561287a98691a434616123032150,
    color 0xa3589704579216384306716483560389779264857912214850210,
    color 0x4a76935068298271405763547a974038618a65349721135680120,
    color 0x4968100832a765493475a83264776490aa7958168721123530120,
    color 0x3680a059614593664372a75a9828a97061623a797312451240150,
    color 0x53642a478356a7980809591387665907484791267612231014230,
    color 0x595421453760a98a3408798a715a785948379a257612213034210,
    color 0x778a69045849137250468861345480732a5763296515216320710,
    color 0x44593759803560867823123716465340882657947312197042510]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2084_2192_2624_4228 : Classical.choose (branch_goal 3 [2084, 2192, 2624, 4228]) :=
  from_color_tree 3 [2084, 2192, 2624, 4228] treecertify2084_2192_2624_4228 (by decide +kernel)

private def treecertify2084_2192_2624_4256 (α : Type) (reject color : Nat → α)
    (branch : List α → α) : α :=
  branch [
    color 0x84252617658a69a793048a596377490a23a749164615123032150,
    color 0x94457a577061a9880462836545639487a364897a8612231103920,
    color 0x433a25549a1975a630868917a6710389587493617912274065420,
    color 0x7594158aa07640259863769a328a8940526358944621123305170,
    color 0x54a5377a7806951164a6891246a9845032345a784628132023510,
    color 0x4a367635809306389748543675247890117294857412216051230,
    color 0x57542885801960a9763a89a736196a705a196375a612213305280,
    color 0x5864396590789017a287a2156a83574094689a755614132203410,
    color 0x563a75896a6345940874193784278093538274917312261015260,
    color 0x54679656937a8649083385a763812705925384977812214041260]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2084_2192_2624_4256 : Classical.choose (branch_goal 3 [2084, 2192, 2624, 4256]) :=
  from_color_tree 3 [2084, 2192, 2624, 4256] treecertify2084_2192_2624_4256 (by decide +kernel)

private def treecertify2084_2192_2624_4288 (α : Type) (reject color : Nat → α)
    (branch : List α → α) : α :=
  branch [
    color 0xa87642749586973930845583a6105876426a5847671231210a230,
    color 0x845534a76991685708a93215730a647585876a427612132203410,
    color 0x366a259870a23543760893a14451908a61785a697912417045230,
    color 0x65a43745a84092a59416878692589750a2a589378621321107340,
    color 0x8a3724406a65809910a798a42406589733a95876a421531163520,
    color 0xa48527987603645910886a425960435a73495a765621321104320,
    color 0x84539417a50676a92087695819084367a678a9347612312204310,
    color 0x8784320469391a59a078478531660875429175864712312560230,
    color 0x596408a073893a572643a9647a467950164579184612132210530,
    color 0x82a96703936583504a72985149310468778164328317512420650,
    color 0xa452397a3810a5938475894166457890a27458967412612065210]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2084_2192_2624_4288 : Classical.choose (branch_goal 3 [2084, 2192, 2624, 4288]) :=
  from_color_tree 3 [2084, 2192, 2624, 4288] treecertify2084_2192_2624_4288 (by decide +kernel)

private def treecertify2084_2192_2624_4356 (α : Type) (reject color : Nat → α)
    (branch : List α → α) : α :=
  branch [
    color 0x3a357693428056804493781475975890319657387821612021640,
    color 0x7a543927502468583579051638480634714987364821619901250,
    color 0x37680a6249458a6506783693471970a45432817a7421512150260,
    color 0x8669845154a037509a56863187237680aa4729637a12274031450,
    color 0x554274769a3895a3401769281640a5497849357a7616123302510,
    color 0x75367483566092134098732491898706aa6857417821425103520,
    color 0x5242743685486909450a793574178901239187567616123032840]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2084_2192_2624_4356 : Classical.choose (branch_goal 3 [2084, 2192, 2624, 4356]) :=
  from_color_tree 3 [2084, 2192, 2624, 4356] treecertify2084_2192_2624_4356 (by decide +kernel)

private def treecertify2084_2192_2624_4368 (α : Type) (reject color : Nat → α)
    (branch : List α → α) : α :=
  branch [
    color 0xa74368534687580a907562571a419408698263147621123402350,
    color 0x48928830973617507589567a47540a261a351864a721123640390,
    color 0xa9843172545087650898927618649507335689429621132703410,
    color 0x465a0904438a37598897a573291a4760898762417612132210430,
    color 0x659374763042a5898a04369876801a972a4817267a12134206130,
    color 0x744356a794560819a048965273017985a43185977512632203160,
    color 0x5a4859326581697907567a18390476a85783a9425641132320410]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2084_2192_2624_4368 : Classical.choose (branch_goal 3 [2084, 2192, 2624, 4368]) :=
  from_color_tree 3 [2084, 2192, 2624, 4368] treecertify2084_2192_2624_4368 (by decide +kernel)

private def treecertify2084_2192_2624_4384 (α : Type) (reject color : Nat → α)
    (branch : List α → α) : α :=
  branch [
    color 0x5452a695a37068791608a738162a68579879a2538621123039510,
    color 0x37a20593a1625760348819a7494850376a4789367821512640510,
    color 0x3a8699613487a5247907143a54532708946a87937421516052610,
    color 0x54406539a83465774025a7a52648a076193761289621213180340,
    color 0x334a54695803548a7107861a36413098296874237921257026450,
    color 0xa45423967878a6309a489a743507649815a821977821312106230,
    color 0x46a802475668950493137159a39a40286297a8367912175530210]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2084_2192_2624_4384 : Classical.choose (branch_goal 3 [2084, 2192, 2624, 4384]) :=
  from_color_tree 3 [2084, 2192, 2624, 4384] treecertify2084_2192_2624_4384 (by decide +kernel)

private def treecertify2084_2192_2624_4416 (α : Type) (reject color : Nat → α)
    (branch : List α → α) : α :=
  branch [
    color 0x94537875a63160a6524086a84298905a728a39577641312024310,
    color 0xa45607397885a969a438634276047a58928456174621312120530,
    color 0x84526734a908569047a57912697a36054697a5315621321104320,
    color 0x7a580135927463082659637a8563708945168437a321941490120,
    color 0x469353688441970592a087a852370a9345169a277a21316025680,
    color 0x73456435a8508710a5984197664a3708567829347812162204310,
    color 0x47519a248618095804696a814865490a372659a34632312035210,
    color 0x5a4279055986a8a639072816328056a7965978219631321107530]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2084_2192_2624_4416 : Classical.choose (branch_goal 3 [2084, 2192, 2624, 4416]) :=
  from_color_tree 3 [2084, 2192, 2624, 4416] treecertify2084_2192_2624_4416 (by decide +kernel)

private def treecertify2084_2192_2624_4612 (α : Type) (reject color : Nat → α)
    (branch : List α → α) : α :=
  branch [
    reject 48,
    color 0x5a417749479558a5a43808a52396280949863a729621213301750,
    color 0x84a9186584934075467087829655607932751963a912321032140,
    color 0xa458a66914a387037905623698449508a6128a948912721032170,
    color 0x83734549565a0816034a77a28343a709528697357512126602140]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2084_2192_2624_4612 : Classical.choose (branch_goal 3 [2084, 2192, 2624, 4612]) :=
  from_color_tree 3 [2084, 2192, 2624, 4612] treecertify2084_2192_2624_4612 (by decide +kernel)

private def treecertify2084_2192_2624_4624 (α : Type) (reject color : Nat → α)
    (branch : List α → α) : α :=
  branch [
    reject 56,
    color 0x839676255a83647019578a1494502978639586a77612143402310,
    color 0x76a59a240649517a4808175469463075268295a77612318082910,
    color 0x5843985269673a095086a75399850a764471685a7612132024130,
    color 0x736490625158a93043743a8763a907865317a9287612451520140]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2084_2192_2624_4624 : Classical.choose (branch_goal 3 [2084, 2192, 2624, 4624]) :=
  from_color_tree 3 [2084, 2192, 2624, 4624] treecertify2084_2192_2624_4624 (by decide +kernel)

private def treecertify2084_2192_2624_4640 (α : Type) (reject color : Nat → α)
    (branch : List α → α) : α :=
  branch [
    color 0x7985a832612943046705985173637408996458235921415067210,
    color 0x734275a44652068098338197a69a8107481a79457812365501230,
    color 0xa65213758a87053607947a825a543208998415328212341094170,
    color 0x83274752a40596309744a639845912087958a6717412356601230,
    color 0x676437574040668592a945287321a590658296377912318081340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2084_2192_2624_4640 : Classical.choose (branch_goal 3 [2084, 2192, 2624, 4640]) :=
  from_color_tree 3 [2084, 2192, 2624, 4640] treecertify2084_2192_2624_4640 (by decide +kernel)

private def treecertify2084_2192_2624_4736 (α : Type) (reject color : Nat → α)
    (branch : List α → α) : α :=
  branch [
    color 0x43a29926809a3454857905867317085647254a61a616132017230,
    color 0x73a870a41883695023724619a4580769361597486812561940520,
    color 0x8324aa605958752967074982a49071a85571689a7512146604120,
    color 0x48371053a27656a024354a679468079533591a473712691940120,
    color 0x69705a21359a44780968a534762048739913782a7212351460150]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2084_2192_2624_4736 : Classical.choose (branch_goal 3 [2084, 2192, 2624, 4736]) :=
  from_color_tree 3 [2084, 2192, 2624, 4736] treecertify2084_2192_2624_4736 (by decide +kernel)

private def treecertify2084_2192_2624_4864 (α : Type) (reject color : Nat → α)
    (branch : List α → α) : α :=
  branch [
    color 0x893593406a3a8546492101a42870713a952867137321576602540,
    color 0x6a45a0426337456508a3678126038457a51379867312721810420,
    color 0x63758462130964596089187533054987646529739512712304210,
    color 0x5433740674a9046957881759652689a0495684318612321012370,
    color 0x9a4451794a2983890477a6183657802a938276517521361630240]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2084_2192_2624_4864 : Classical.choose (branch_goal 3 [2084, 2192, 2624, 4864]) :=
  from_color_tree 3 [2084, 2192, 2624, 4864] treecertify2084_2192_2624_4864 (by decide +kernel)

private def treecertify2084_2192_2624_5124 (α : Type) (reject color : Nat → α)
    (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2084_2192_2624_5124 : Classical.choose (branch_goal 3 [2084, 2192, 2624, 5124]) :=
  from_color_tree 3 [2084, 2192, 2624, 5124] treecertify2084_2192_2624_5124 (by decide +kernel)

private def treecertify2084_2192_2624_5136 (α : Type) (reject color : Nat → α)
    (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2084_2192_2624_5136 : Classical.choose (branch_goal 3 [2084, 2192, 2624, 5136]) :=
  from_color_tree 3 [2084, 2192, 2624, 5136] treecertify2084_2192_2624_5136 (by decide +kernel)

private def treecertify2084_2192_2624_5152 (α : Type) (reject color : Nat → α)
    (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2084_2192_2624_5152 : Classical.choose (branch_goal 3 [2084, 2192, 2624, 5152]) :=
  from_color_tree 3 [2084, 2192, 2624, 5152] treecertify2084_2192_2624_5152 (by decide +kernel)

private def treecertify2084_2192_2624_5184 (α : Type) (reject color : Nat → α)
    (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2084_2192_2624_5184 : Classical.choose (branch_goal 3 [2084, 2192, 2624, 5184]) :=
  from_color_tree 3 [2084, 2192, 2624, 5184] treecertify2084_2192_2624_5184 (by decide +kernel)

private def treecertify2084_2192_2624_5248 (α : Type) (reject color : Nat → α)
    (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2084_2192_2624_5248 : Classical.choose (branch_goal 3 [2084, 2192, 2624, 5248]) :=
  from_color_tree 3 [2084, 2192, 2624, 5248] treecertify2084_2192_2624_5248 (by decide +kernel)

private def treecertify2084_2192_2624_5376 (α : Type) (reject color : Nat → α)
    (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2084_2192_2624_5376 : Classical.choose (branch_goal 3 [2084, 2192, 2624, 5376]) :=
  from_color_tree 3 [2084, 2192, 2624, 5376] treecertify2084_2192_2624_5376 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2084_2192_2624 : Classical.choose (branch_goal 4 [2084, 2192, 2624]) := by
  apply from_cover_goal 3 [2084, 2192, 2624] [3328, 4144, 4164, 4176, 4228, 4256, 4288, 4356, 4368, 4384, 4416, 4612, 4624, 4640, 4736, 4864, 5124, 5136, 5152, 5184, 5248, 5376] [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  · decide +kernel
  · apply (Classical.choose_spec (cover_goal 3 [2084, 2192, 2624] [3328, 4144, 4164, 4176, 4228, 4256, 4288, 4356, 4368, 4384, 4416, 4612, 4624, 4640, 4736, 4864, 5124, 5136, 5152, 5184, 5248, 5376])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_goal 3 [2084, 2192, 2624, 3328])).mp certify2084_2192_2624_3328 ht
    · exact (Classical.choose_spec (branch_goal 3 [2084, 2192, 2624, 4144])).mp certify2084_2192_2624_4144 ht
    · exact (Classical.choose_spec (branch_goal 3 [2084, 2192, 2624, 4164])).mp certify2084_2192_2624_4164 ht
    · exact (Classical.choose_spec (branch_goal 3 [2084, 2192, 2624, 4176])).mp certify2084_2192_2624_4176 ht
    · exact (Classical.choose_spec (branch_goal 3 [2084, 2192, 2624, 4228])).mp certify2084_2192_2624_4228 ht
    · exact (Classical.choose_spec (branch_goal 3 [2084, 2192, 2624, 4256])).mp certify2084_2192_2624_4256 ht
    · exact (Classical.choose_spec (branch_goal 3 [2084, 2192, 2624, 4288])).mp certify2084_2192_2624_4288 ht
    · exact (Classical.choose_spec (branch_goal 3 [2084, 2192, 2624, 4356])).mp certify2084_2192_2624_4356 ht
    · exact (Classical.choose_spec (branch_goal 3 [2084, 2192, 2624, 4368])).mp certify2084_2192_2624_4368 ht
    · exact (Classical.choose_spec (branch_goal 3 [2084, 2192, 2624, 4384])).mp certify2084_2192_2624_4384 ht
    · exact (Classical.choose_spec (branch_goal 3 [2084, 2192, 2624, 4416])).mp certify2084_2192_2624_4416 ht
    · exact (Classical.choose_spec (branch_goal 3 [2084, 2192, 2624, 4612])).mp certify2084_2192_2624_4612 ht
    · exact (Classical.choose_spec (branch_goal 3 [2084, 2192, 2624, 4624])).mp certify2084_2192_2624_4624 ht
    · exact (Classical.choose_spec (branch_goal 3 [2084, 2192, 2624, 4640])).mp certify2084_2192_2624_4640 ht
    · exact (Classical.choose_spec (branch_goal 3 [2084, 2192, 2624, 4736])).mp certify2084_2192_2624_4736 ht
    · exact (Classical.choose_spec (branch_goal 3 [2084, 2192, 2624, 4864])).mp certify2084_2192_2624_4864 ht
    · exact (Classical.choose_spec (branch_goal 3 [2084, 2192, 2624, 5124])).mp certify2084_2192_2624_5124 ht
    · exact (Classical.choose_spec (branch_goal 3 [2084, 2192, 2624, 5136])).mp certify2084_2192_2624_5136 ht
    · exact (Classical.choose_spec (branch_goal 3 [2084, 2192, 2624, 5152])).mp certify2084_2192_2624_5152 ht
    · exact (Classical.choose_spec (branch_goal 3 [2084, 2192, 2624, 5184])).mp certify2084_2192_2624_5184 ht
    · exact (Classical.choose_spec (branch_goal 3 [2084, 2192, 2624, 5248])).mp certify2084_2192_2624_5248 ht
    · exact (Classical.choose_spec (branch_goal 3 [2084, 2192, 2624, 5376])).mp certify2084_2192_2624_5376 ht

private def treecertify2084_2192_4144 (α : Type) (reject color : Nat → α)
    (branch : List α → α) : α :=
  branch [
    reject 2,
    branch [
    reject 32,
    reject 32,
    reject 32,
    reject 7,
    reject 7],
    branch [
    reject 36,
    reject 48,
    color 0x45a26879a57925079082845365349a06713a96756712341034120,
    reject 7,
    reject 7],
    branch [
    reject 36,
    reject 36,
    reject 7,
    reject 7],
    branch [
    reject 48,
    color 0x48a91335a97567a740668a43950769482954612a6412321250130,
    reject 7,
    reject 7],
    branch [
    reject 48,
    reject 48,
    reject 48],
    branch [
    reject 7,
    color 0xa74825a341908a669785693725803764a9168a756412321305120,
    color 0x7a359a88094418056078475165604738937a26948412312965210],
    branch [
    reject 7,
    reject 7,
    color 0x9a3454589136874a70636587a542670897586a946721321092130],
    branch [
    reject 7,
    reject 7,
    reject 7],
    reject 7,
    reject 7,
    reject 7,
    reject 7]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2084_2192_4144 : Classical.choose (branch_goal 4 [2084, 2192, 4144]) :=
  from_color_tree 4 [2084, 2192, 4144] treecertify2084_2192_4144 (by decide +kernel)

private def treecertify2084_2192_4164 (α : Type) (reject color : Nat → α)
    (branch : List α → α) : α :=
  branch [
    branch [
    reject 6,
    reject 18,
    color 0x49435a9763a818052690772641a3740898a769246a13216024310,
    reject 7,
    reject 7],
    branch [
    reject 6,
    reject 6,
    reject 6,
    reject 6],
    branch [
    reject 18,
    color 0x474695530746167680394a124832978a668a35929828115302540,
    reject 7,
    reject 7],
    branch [
    reject 18,
    reject 18,
    reject 18],
    branch [
    reject 7,
    color 0x64231975704aa53705a8941892798746a3a689428756312201350,
    color 0x3564653471a8830a92805267951a90768685a2975717312026310],
    branch [
    reject 7,
    reject 7,
    color 0x534776489a72a80a6930435287986097a92a31688714221063140],
    branch [
    reject 7,
    reject 7,
    reject 7],
    reject 7,
    reject 7,
    reject 7,
    reject 7]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2084_2192_4164 : Classical.choose (branch_goal 4 [2084, 2192, 4164]) :=
  from_color_tree 4 [2084, 2192, 4164] treecertify2084_2192_4164 (by decide +kernel)

private def treecertify2084_2192_4176 (α : Type) (reject color : Nat → α)
    (branch : List α → α) : α :=
  branch [
    reject 34,
    branch [
    reject 38,
    reject 50,
    color 0x39a6a43369802507034541729406795838741a359426121157620,
    reject 7,
    reject 7],
    branch [
    reject 38,
    reject 38,
    reject 7,
    reject 7],
    branch [
    reject 50,
    color 0x529582963014652a8701a47984076859373958419a13231407620,
    reject 7,
    reject 7],
    branch [
    reject 50,
    reject 50,
    reject 50],
    branch [
    reject 7,
    color 0x9683a437402a860085327918a475086933a195473462121179620,
    color 0x9a85467406254797860213a955a04179654938616512323301420],
    branch [
    reject 7,
    reject 7,
    color 0x54366671407a3989780197a86982075a33859a41a725321012560],
    branch [
    reject 7,
    reject 7,
    reject 7],
    reject 7,
    reject 7,
    reject 7,
    reject 7]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2084_2192_4176 : Classical.choose (branch_goal 4 [2084, 2192, 4176]) :=
  from_color_tree 4 [2084, 2192, 4176] treecertify2084_2192_4176 (by decide +kernel)

private def treecertify2084_2192_4256 (α : Type) (reject color : Nat → α)
    (branch : List α → α) : α :=
  branch [
    reject 127,
    reject 127,
    branch [
    color 0x489a16a2457075053a7689835a668730423568a46312312041290,
    reject 127,
    reject 7,
    reject 7],
    branch [
    reject 48,
    color 0x359762a3a83774545706816a4938450974a125937421612081260,
    color 0x892306a54892206465709345768a09381914a7539312317781260],
    reject 127,
    branch [
    reject 7,
    reject 7,
    color 0x98735a63096548745a0496758587a049212948767521321082130],
    reject 127,
    reject 7,
    reject 7,
    reject 7,
    reject 7]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2084_2192_4256 : Classical.choose (branch_goal 4 [2084, 2192, 4256]) :=
  from_color_tree 4 [2084, 2192, 4256] treecertify2084_2192_4256 (by decide +kernel)

private def treecertify2084_2192_4288 (α : Type) (reject color : Nat → α)
    (branch : List α → α) : α :=
  branch [
    reject 127,
    reject 127,
    branch [
    color 0x39381a564607478875690a82351047836893416a7615212203450,
    reject 127,
    reject 7,
    reject 7],
    branch [
    reject 48,
    color 0x6543a69440a587a68723013978548579a79186455731212201430,
    color 0x3462415290a679865a4808679a278069498a61578715721054120],
    branch [
    reject 7,
    color 0x2469a86139a1230320489754a45709683435a7693675271045120,
    color 0x53659043192693aa0588673a4908a57324a218593714621240160],
    branch [
    reject 7,
    reject 7,
    color 0x5349a66710850195a8718279694278a0527894a38764521012460],
    branch [
    reject 7,
    reject 7,
    reject 7],
    reject 7,
    reject 7,
    reject 7,
    reject 7]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2084_2192_4288 : Classical.choose (branch_goal 4 [2084, 2192, 4288]) :=
  from_color_tree 4 [2084, 2192, 4288] treecertify2084_2192_4288 (by decide +kernel)

private def treecertify2084_2192_4416 (α : Type) (reject color : Nat → α)
    (branch : List α → α) : α :=
  branch [
    branch [
    reject 48,
    color 0x6979492520140877586947a138585670446a85234512313306210,
    color 0x17a25945305487a4718908a96719058a46437a956532123042310],
    reject 127,
    branch [
    reject 7,
    reject 7,
    color 0x34629157698a076840595783494207836178a4694753121032150],
    reject 127,
    reject 7,
    reject 7,
    reject 7,
    reject 7]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2084_2192_4416 : Classical.choose (branch_goal 4 [2084, 2192, 4416]) :=
  from_color_tree 4 [2084, 2192, 4416] treecertify2084_2192_4416 (by decide +kernel)

private def treecertify2084_2192_4612 (α : Type) (reject color : Nat → α)
    (branch : List α → α) : α :=
  branch [
    reject 48,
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
private theorem certify2084_2192_4612 : Classical.choose (branch_goal 4 [2084, 2192, 4612]) :=
  from_color_tree 4 [2084, 2192, 4612] treecertify2084_2192_4612 (by decide +kernel)

private def treecertify2084_2192_4640 (α : Type) (reject color : Nat → α)
    (branch : List α → α) : α :=
  branch [
    reject 7,
    reject 7,
    branch [
    ],
    branch [
    ],
    branch [
    ]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2084_2192_4640 : Classical.choose (branch_goal 4 [2084, 2192, 4640]) :=
  from_color_tree 4 [2084, 2192, 4640] treecertify2084_2192_4640 (by decide +kernel)

private def treecertify2084_2192_4672 (α : Type) (reject color : Nat → α)
    (branch : List α → α) : α :=
  branch [
    reject 7,
    reject 7,
    reject 7,
    reject 135,
    branch [
    ]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2084_2192_4672 : Classical.choose (branch_goal 4 [2084, 2192, 4672]) :=
  from_color_tree 4 [2084, 2192, 4672] treecertify2084_2192_4672 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2084_2192 : Classical.choose (branch_goal 5 [2084, 2192]) := by
  apply from_cover_goal 4 [2084, 2192] [2368, 2624, 4144, 4164, 4176, 4256, 4288, 4416, 4612, 4640, 4672] [0, 0, 128, 8, 8, 1, 0, 0, 0, 128, 0, 0, 128, 128, 128, 0, 0, 128, 0, 0, 128, 128, 8, 8, 8, 8, 8, 8]
  · decide +kernel
  · apply (Classical.choose_spec (cover_goal 4 [2084, 2192] [2368, 2624, 4144, 4164, 4176, 4256, 4288, 4416, 4612, 4640, 4672])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_goal 4 [2084, 2192, 2368])).mp certify2084_2192_2368 ht
    · exact (Classical.choose_spec (branch_goal 4 [2084, 2192, 2624])).mp certify2084_2192_2624 ht
    · exact (Classical.choose_spec (branch_goal 4 [2084, 2192, 4144])).mp certify2084_2192_4144 ht
    · exact (Classical.choose_spec (branch_goal 4 [2084, 2192, 4164])).mp certify2084_2192_4164 ht
    · exact (Classical.choose_spec (branch_goal 4 [2084, 2192, 4176])).mp certify2084_2192_4176 ht
    · exact (Classical.choose_spec (branch_goal 4 [2084, 2192, 4256])).mp certify2084_2192_4256 ht
    · exact (Classical.choose_spec (branch_goal 4 [2084, 2192, 4288])).mp certify2084_2192_4288 ht
    · exact (Classical.choose_spec (branch_goal 4 [2084, 2192, 4416])).mp certify2084_2192_4416 ht
    · exact (Classical.choose_spec (branch_goal 4 [2084, 2192, 4612])).mp certify2084_2192_4612 ht
    · exact (Classical.choose_spec (branch_goal 4 [2084, 2192, 4640])).mp certify2084_2192_4640 ht
    · exact (Classical.choose_spec (branch_goal 4 [2084, 2192, 4672])).mp certify2084_2192_4672 ht

private def treecertify2084_2240 (α : Type) (reject color : Nat → α)
    (branch : List α → α) : α :=
  branch [
    reject 3,
    reject 15,
    branch [
    reject 7,
    reject 0,
    branch [
    reject 2,
    reject 32,
    reject 36,
    color 0x3a655926a27062738404968134819076a183759a7921435014520,
    reject 48,
    color 0x346245898864996307a74961a5a17068317a24357821532015290,
    color 0x3a658568727909763404186934190a287952716a7221435014530,
    reject 56,
    color 0x534964568370968a3046453a15a97801228619a77a12174025930,
    color 0x443976130398065873486547a5614890275698427821257012930,
    color 0x6353649134809972580a9675265a9074115a48767521723016320],
    branch [
    reject 2,
    color 0x94238540766926a287940765394a0975815468734881123305120,
    reject 6,
    color 0x43782a17090579a2475866a582318630756a4183651526990a120,
    reject 18,
    color 0x57937219a401929406a78a9865267a85316548734531234806120,
    color 0x752a6301802739a2658748a9746138405476a913471642990a120,
    reject 26,
    color 0x37493811903509a4526785284397439066815473a525621076120,
    color 0x5a3899408a74664259a707854a943708132a78514615132021390,
    color 0x5648a719534293a90824665438a48a059a9615877412361250130],
    branch [
    reject 34,
    color 0xa46390a78584a5378695319467694520a25619745621231170230,
    reject 38,
    color 0x3954462a477982539a02187936183507a87a95167821634016420,
    reject 50,
    color 0x3a5976058778194a0521428352053a68789634a7a761124240610,
    color 0x953a6248283744095864197658304297a186a7934951231710250,
    reject 58,
    color 0x565731449374029306a35a9614829a057a8652977a21173025410,
    color 0x4873489651a08563a099681576574908375962343621132054210,
    color 0xa560962841753750486917438348079a684a27937421652310250],
    branch [
    reject 32,
    color 0x628095a423891495a7082a7926370816514685737553174340120,
    color 0x5974036081a029a2486753254a6a6340875a8143a421157873120,
    reject 64,
    color 0x67a0307186a359a27465894283789740546579134321126590120,
    color 0xa7818040306a29a284765359a246a53085461a936414251938120,
    reject 72,
    color 0x536364a790785842610598159624598a798432675612213074310,
    color 0x5963474a4765a542896709148626380a78a792317612231018340,
    color 0x48a96370291809a2478565362a77a380985479a3a914215054120],
    branch [
    reject 36,
    color 0x968247a32613940597854361a57083469865a9434371182a05210,
    color 0x6458a256974305379a8935786819a50642a789547621132041230,
    reject 80,
    color 0x3865a9467394897480a4a7625516078292593a767621153021340,
    color 0x6472875043a865786409435a7813509a6a94285336211320a1270,
    reject 88,
    color 0x85365749354805a170949a875628091437694a387912267012650,
    color 0x6987057aa1064a843094298173980647aa6479324921132328610,
    color 0x536064594a16870a8398624755790a86398a32757812412250140],
    branch [
    color 0x9a50596472813892076a472538a68035414875637512617340120,
    color 0x37759a4637068945203a9415798063a722837146a315281102850,
    color 0x675010324a69a247685a8256385693a04814957335123419a0120,
    color 0x53a08049834919a26475873592669370a14856a33912215a60120,
    color 0x38616a597273994058a2437a545281079a9786427212536041630,
    color 0x867a75033059a27465853246a59a63108189a4636921184407120,
    color 0x567469378a17914326a059a841240798683256a99628123034710,
    color 0x634859647238a2a9607a1379457408132927a8157a12539015860,
    color 0x594765783a034916708a43826a8690527285967a8612231014530,
    color 0x93785847a964a510923253a976379508146813577512264041620],
    branch [
    reject 68,
    color 0xa54836279a15094250a6882645968907391758635641312023140,
    color 0x8303a242924312a6950879345a65a634718746536451678780120,
    color 0x76048a62681329a27604532579a90538418765434931417580120,
    reject 76,
    color 0x55a849a6784759406573a839a467061853a615827612123230140,
    color 0x5a640868792458a340751457136a0976883564a95812123730210,
    color 0x6300a8695342a9a52784625843949310a98465138416128a50120],
    branch [
    reject 84,
    color 0x24a5796579806536024625849398140a714638794617312023150,
    color 0x946a54806a7295168703597a4279a65382a736895614321013240,
    color 0x9a85620446a90409875186357735098647654983a521312473210,
    reject 92,
    color 0xa6438446372099510a727358a57a8693198a71647812524015620,
    color 0x95a48a803475037694813965a6318590762713957a21472031240,
    color 0x350079159526797863427954864a7980389146353512421680120],
    branch [
    color 0x975369a46305279a048262a859489a05618645736441213308120,
    color 0x9453648a5776850476a89a51463780492186a3924612321210350,
    color 0x78465a093029a286475a52386a615830716a9583862131990a120,
    color 0xa74036518739a2687455278944385970614958635412321960120,
    color 0x5a0367598674a74a18035163948048a9585a27964621213350210,
    color 0x45746935849a082a5072758916a407193819a7467912625016420,
    color 0x650381874764a9067353685496745098259146a27412321290130,
    color 0x883330a270a9a527648a68452a196580361489535321514406120],
    branch [
    color 0x6a8a2073938174652089a97435203567816748538912514460120,
    color 0x98582430368a0970164a54972407968534987a537421651139820,
    color 0x473719076959a2864579a26386835a407a178943392142150a120,
    color 0x640389a12899a275864764253391a6408581a7638942317a70120,
    color 0x35578360609129a26758442a97589640391645834612417703120,
    color 0x97098043a79524597863875a15a1862092a149834a16213630270,
    color 0xa66593404584681375a5812a63759680439a46727512712203910,
    color 0x8771a080a239a526784948a25a489570619a85735721541609120],
    branch [
    reject 48,
    color 0x516470638465a3407a9589a8674a0296183752917625213130240,
    color 0x984930867843a6a2301597a2541098743a954327a612125570810,
    color 0xa680579342759324508615873160978a49a452877512143320910,
    color 0x8873a104107399a487562325a766a130854968a37925124a05120],
    branch [
    reject 56,
    color 0x73143750a40a55426989278646845970a639187a7421623501320,
    color 0xa50724a863745867a3991287a4786095343a95819712961510420,
    color 0x3684427337896a90715a953815034968746789a37912152520410,
    color 0xa57498578360949860762483134760129195362a7921325014580],
    branch [
    color 0x9317a848362049a574628459273973a087a89563a861215059120,
    color 0x952867459673aa34079357416946a30588195346a612821018270,
    color 0x346586501909a5724689472a66715930849178538623814037120,
    color 0x847a63794533a946508a689475092781323a65977312126501240,
    color 0x869274503709a576428685732a731890416a58435921415036120],
    branch [
    color 0x2675688940a523890a147471968927053a1347967a12436301280,
    color 0x93660430540714693782748134735980659874627612152829510,
    color 0x665719a03709a4725688296345364890a75148638921821035120,
    color 0x537445468a0842706959648a7635870a18a65731a612132021340,
    color 0x583570987a6a421609569715264859a7396871435614321043820],
    branch [
    color 0x64046a57723a19a58274637652449630a765a1935412195930120,
    color 0x9a5792a036870738a6535648a54638109892651478124320142a0,
    color 0x86957130a309a4826573259a65a71360465a4813a321429084120,
    color 0x54a08653798749a86517931a66837a90565297a33612132450210,
    color 0x574a70894a554369a81418697a687950389532677612312043210],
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
    ]],
    reject 7,
    reject 7,
    reject 0,
    branch [
    reject 2,
    reject 32,
    reject 36,
    branch [
    reject 48,
    reject 100,
    reject 7,
    reject 7],
    reject 48,
    branch [
    reject 7,
    reject 112,
    reject 112],
    branch [
    reject 7,
    reject 7,
    color 0x5864a47293608345a0869753a521860948a546176413217025130],
    branch [
    reject 7,
    reject 7,
    reject 7],
    reject 7,
    reject 7,
    reject 7,
    reject 7],
    branch [
    reject 2,
    branch [
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    reject 2],
    reject 6,
    branch [
    reject 6,
    reject 6,
    reject 6,
    reject 6],
    reject 18,
    branch [
    reject 7,
    reject 18,
    reject 18],
    branch [
    reject 7,
    reject 7,
    color 0x8a70046969823a924687559a427a18603754a8139612514350120],
    branch [
    reject 7,
    reject 7,
    reject 7],
    reject 7,
    reject 7,
    reject 7,
    reject 7],
    branch [
    reject 34,
    branch [
    reject 36,
    reject 50,
    reject 98,
    reject 7,
    reject 7],
    reject 38,
    branch [
    reject 50,
    reject 102,
    reject 7,
    reject 7],
    reject 50,
    branch [
    reject 7,
    reject 114,
    reject 114],
    branch [
    reject 7,
    reject 7,
    color 0x35a30108a78054a9732825674457689034a175685721621643120],
    branch [
    reject 7,
    reject 7,
    reject 7],
    reject 7,
    reject 7,
    reject 7,
    reject 7],
    branch [
    reject 32,
    branch [
    reject 32,
    reject 32,
    reject 7,
    reject 7],
    branch [
    reject 34,
    reject 34,
    reject 7,
    reject 7],
    reject 64,
    branch [
    reject 7,
    color 0x863a48213230792a760547a93659570845418763a912641058120,
    reject 72],
    branch [
    reject 7,
    reject 7,
    reject 72],
    branch [
    reject 7,
    reject 7,
    reject 7],
    reject 7,
    reject 7,
    reject 7,
    reject 7],
    branch [
    reject 36,
    branch [
    reject 80,
    reject 128,
    reject 7,
    reject 7],
    branch [
    reject 80,
    reject 130,
    reject 7,
    reject 7],
    reject 80,
    branch [
    reject 7,
    color 0x5384269a896a06810371576a39a437028375819a3772521015960,
    reject 168],
    branch [
    reject 7,
    reject 7,
    reject 168],
    branch [
    reject 7,
    reject 7,
    reject 7],
    reject 7,
    reject 7,
    reject 7,
    reject 7],
    branch [
    reject 36,
    reject 132,
    branch [
    color 0x8793a8415a06274209685926a386790a414586739851321304120,
    color 0x496837857314aa592062a468956209183a8576236312347015740,
    reject 7,
    reject 7],
    branch [
    reject 48,
    reject 50,
    reject 84],
    branch [
    reject 7,
    reject 146,
    reject 180],
    branch [
    reject 7,
    reject 7,
    color 0x37800863962a924567875429a981a750359748137512514a90120],
    branch [
    reject 7,
    reject 7,
    reject 7],
    reject 7,
    reject 7,
    reject 7,
    reject 7],
    branch [
    reject 68,
    branch [
    reject 7,
    color 0x6571457803082a952648749267536a50887594637821914a09120,
    reject 76],
    branch [
    reject 7,
    reject 7,
    reject 76],
    branch [
    reject 7,
    reject 7,
    reject 7],
    reject 7,
    reject 7,
    reject 7,
    reject 7],
    branch [
    reject 84,
    branch [
    reject 7,
    color 0x4535639a892a7671038a28659689054a76348a595714221016420,
    reject 172],
    branch [
    reject 7,
    reject 7,
    reject 172],
    branch [
    reject 7,
    reject 7,
    reject 7],
    reject 7,
    reject 7,
    reject 7,
    reject 7],
    branch [
    branch [
    reject 48,
    reject 50,
    reject 80],
    branch [
    reject 7,
    reject 146,
    reject 176],
    branch [
    reject 7,
    reject 7,
    color 0x645893372709315076a9846a5a423908776289343751621014250],
    branch [
    reject 7,
    reject 7,
    reject 7],
    reject 7,
    reject 7,
    reject 7,
    reject 7],
    branch [
    branch [
    reject 48,
    reject 48,
    reject 80],
    branch [
    reject 7,
    reject 144,
    reject 176],
    branch [
    reject 7,
    reject 7,
    color 0x6452679a39053180967897516a7386042a1437826742321014a90],
    branch [
    reject 7,
    reject 7,
    reject 7],
    reject 7,
    reject 7,
    reject 7,
    reject 7],
    branch [
    reject 48,
    reject 48,
    reject 50,
    branch [
    ],
    branch [
    ]],
    branch [
    reject 7,
    reject 144,
    reject 146,
    branch [
    ],
    branch [
    ]],
    branch [
    reject 7,
    reject 7,
    branch [
    ],
    branch [
    ],
    branch [
    ]],
    branch [
    reject 7,
    reject 7,
    reject 7,
    branch [
    ],
    branch [
    ]],
    branch [
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    branch [
    ]],
    branch [
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7],
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2084_2240 : Classical.choose (branch_goal 5 [2084, 2240]) :=
  from_color_tree 5 [2084, 2240] treecertify2084_2240 (by decide +kernel)

private def treecertify2084_2688 (α : Type) (reject color : Nat → α)
    (branch : List α → α) : α :=
  branch [
    reject 7,
    reject 7,
    branch [
    reject 0,
    branch [
    reject 2,
    reject 32,
    reject 96,
    reject 11,
    reject 11,
    reject 15,
    reject 15,
    color 0x6403524898963658927451867573461099671a547421372150380,
    reject 11,
    reject 11,
    reject 11],
    branch [
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    color 0x782805694809367a3542117a63568750456874a9a621312407830,
    reject 10,
    reject 10,
    reject 11],
    branch [
    reject 32,
    reject 98,
    reject 11,
    reject 11,
    reject 15,
    reject 15,
    color 0x54932a786198a504673679345378a0691813297a7821462310240,
    reject 11,
    reject 11,
    reject 11],
    branch [
    reject 32,
    reject 32,
    reject 32,
    reject 32,
    color 0xa9702469577657584013a4638195028979583a465616123340210,
    color 0x76003a87138299a27584664925713760896a5143a624415530120,
    reject 32,
    reject 40,
    color 0x37146590a78519a65482786234a1768097489163492a324a03120,
    color 0x5600a3794a9863951a7828a2367765409489a2567512341210430],
    branch [
    reject 11,
    reject 128,
    reject 128,
    reject 15,
    color 0x28086431957565027a39a3781a496078567a42893641132520410,
    color 0x9a60864a53479a509388726518a50476348352673512132280410,
    reject 128,
    reject 27,
    color 0x469038a219574a830466843795308a69297385a27321561120540,
    color 0x35088967467837a435991742a60529a837a953217312461210640],
    branch [
    reject 11,
    reject 11,
    color 0x4a3270586099a527648875a626a1879047865143562114590a120,
    reject 15,
    reject 15,
    color 0x8475538976054a936081864253645072945976319612231014780,
    color 0x5186a7908a09a458627623459396a8407786a1436812231073120,
    reject 27,
    reject 27,
    color 0x347350860929a8257466832757469510a71689436921148503120],
    branch [
    reject 11,
    reject 11,
    reject 11,
    reject 15,
    reject 15,
    reject 15,
    color 0x73728994756640315a25a4238a947058685a76394a21691180720,
    reject 27,
    reject 27,
    reject 27],
    reject 11,
    reject 11,
    reject 11,
    reject 11,
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    branch [
    reject 11,
    reject 11,
    reject 11,
    reject 11,
    color 0x46159a682451738642a7a23895978630461a87399323591410520],
    reject 11,
    reject 11,
    reject 11,
    reject 11,
    reject 11],
    reject 0,
    branch [
    reject 2,
    reject 32,
    reject 96,
    reject 36,
    reject 96,
    reject 15,
    reject 15,
    branch [
    reject 15,
    reject 15,
    reject 100],
    reject 15,
    reject 15,
    reject 15,
    branch [
    ]],
    branch [
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    branch [
    reject 6,
    reject 6,
    reject 6],
    reject 10,
    reject 10,
    reject 15,
    branch [
    ]],
    branch [
    reject 32,
    reject 98,
    reject 36,
    reject 98,
    reject 15,
    reject 15,
    branch [
    reject 15,
    reject 15,
    reject 102],
    reject 15,
    reject 15,
    reject 15,
    branch [
    ]],
    branch [
    reject 32,
    reject 32,
    reject 32,
    reject 32,
    branch [
    reject 32,
    reject 32,
    reject 32],
    branch [
    reject 34,
    reject 34,
    reject 34],
    reject 32,
    reject 40,
    branch [
    ],
    branch [
    ],
    reject 40],
    branch [
    reject 36,
    reject 128,
    reject 128,
    reject 15,
    branch [
    reject 56,
    reject 128,
    reject 128],
    branch [
    reject 56,
    reject 130,
    reject 130],
    reject 128,
    reject 56,
    branch [
    ],
    branch [
    ],
    reject 136],
    branch [
    reject 36,
    reject 132,
    branch [
    reject 15,
    reject 15,
    reject 56,
    reject 152],
    reject 15,
    reject 15,
    branch [
    reject 56,
    reject 152,
    color 0x3786a9304607583942a14a78247968503a749681a421321017620],
    branch [
    reject 56,
    reject 152,
    color 0x47618a3957843092a568456795769048398a51476521321340120],
    reject 56,
    reject 152,
    branch [
    ],
    branch [
    ]],
    branch [
    reject 36,
    reject 132,
    branch [
    reject 15,
    reject 15,
    reject 58,
    reject 154],
    reject 15,
    reject 15,
    reject 15,
    branch [
    reject 58,
    reject 154,
    color 0x4890956486742603a75a75483a74092868276a498a21351320150],
    branch [
    ],
    branch [
    ],
    branch [
    ],
    branch [
    ]],
    branch [
    reject 15,
    reject 15,
    reject 15,
    reject 44,
    reject 44,
    branch [
    ],
    reject 44],
    branch [
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    reject 140,
    branch [
    ],
    reject 140],
    branch [
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    branch [
    ],
    branch [
    ]],
    branch [
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    branch [
    ]],
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    branch [
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    branch [
    ]],
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    reject 15,
    branch [
    ]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2084_2688 : Classical.choose (branch_goal 5 [2084, 2688]) :=
  from_color_tree 5 [2084, 2688] treecertify2084_2688 (by decide +kernel)

private def treecertify2084_4144 (α : Type) (reject color : Nat → α)
    (branch : List α → α) : α :=
  branch [
    reject 2,
    reject 32,
    reject 96,
    reject 3,
    reject 3,
    reject 15,
    reject 15,
    reject 96,
    reject 3,
    reject 7,
    reject 7,
    reject 7,
    reject 3]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2084_4144 : Classical.choose (branch_goal 5 [2084, 4144]) :=
  from_color_tree 5 [2084, 4144] treecertify2084_4144 (by decide +kernel)

private def treecertify2084_4164 (α : Type) (reject color : Nat → α)
    (branch : List α → α) : α :=
  branch [
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    reject 2]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2084_4164 : Classical.choose (branch_goal 5 [2084, 4164]) :=
  from_color_tree 5 [2084, 4164] treecertify2084_4164 (by decide +kernel)

private def treecertify2084_4176 (α : Type) (reject color : Nat → α)
    (branch : List α → α) : α :=
  branch [
    reject 32,
    reject 98,
    reject 3,
    reject 3,
    reject 15,
    reject 15,
    reject 98,
    reject 3,
    reject 7,
    reject 7,
    reject 7,
    reject 3]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2084_4176 : Classical.choose (branch_goal 5 [2084, 4176]) :=
  from_color_tree 5 [2084, 4176] treecertify2084_4176 (by decide +kernel)

private def treecertify2084_4228 (α : Type) (reject color : Nat → α)
    (branch : List α → α) : α :=
  branch [
    reject 32,
    reject 32,
    reject 32,
    reject 32,
    reject 32,
    reject 32,
    reject 32,
    reject 7,
    reject 7,
    reject 7,
    reject 7]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2084_4228 : Classical.choose (branch_goal 5 [2084, 4228]) :=
  from_color_tree 5 [2084, 4228] treecertify2084_4228 (by decide +kernel)

private def treecertify2084_4240 (α : Type) (reject color : Nat → α)
    (branch : List α → α) : α :=
  branch [
    reject 3,
    reject 128,
    reject 128,
    reject 15,
    reject 128,
    reject 128,
    reject 128,
    reject 7,
    reject 7,
    reject 7,
    reject 7]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2084_4240 : Classical.choose (branch_goal 5 [2084, 4240]) :=
  from_color_tree 5 [2084, 4240] treecertify2084_4240 (by decide +kernel)

private def treecertify2084_4256 (α : Type) (reject color : Nat → α)
    (branch : List α → α) : α :=
  branch [
    reject 3,
    reject 3,
    branch [
    reject 15,
    reject 15,
    reject 7,
    reject 7],
    reject 15,
    reject 15,
    branch [
    reject 7,
    reject 7,
    branch [
    ]],
    branch [
    reject 7,
    reject 7,
    reject 7],
    reject 7,
    reject 7,
    reject 7,
    reject 7]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2084_4256 : Classical.choose (branch_goal 5 [2084, 4256]) :=
  from_color_tree 5 [2084, 4256] treecertify2084_4256 (by decide +kernel)

private def treecertify2084_4288 (α : Type) (reject color : Nat → α)
    (branch : List α → α) : α :=
  branch [
    reject 3,
    reject 3,
    reject 3,
    reject 15,
    reject 15,
    reject 15,
    branch [
    reject 7,
    reject 7,
    reject 7],
    reject 7,
    reject 7,
    reject 7,
    reject 7]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2084_4288 : Classical.choose (branch_goal 5 [2084, 4288]) :=
  from_color_tree 5 [2084, 4288] treecertify2084_4288 (by decide +kernel)

private def treecertify2084_4736 (α : Type) (reject color : Nat → α)
    (branch : List α → α) : α :=
  branch [
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    branch [
    ]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2084_4736 : Classical.choose (branch_goal 5 [2084, 4736]) :=
  from_color_tree 5 [2084, 4736] treecertify2084_4736 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2084 : Classical.choose (branch_goal 6 [2084]) := by
  apply from_cover_goal 5 [2084] [2128, 2192, 2240, 2688, 4144, 4164, 4176, 4228, 4240, 4256, 4288, 4736] [0, 0, 0, 4, 4, 16, 16, 0, 4, 8, 8, 8, 4, 1, 0, 0, 0, 0, 0, 0, 0, 4, 4, 4, 4, 16, 16, 16, 16, 0, 4, 8, 8, 8, 8, 8, 4]
  · decide +kernel
  · apply (Classical.choose_spec (cover_goal 5 [2084] [2128, 2192, 2240, 2688, 4144, 4164, 4176, 4228, 4240, 4256, 4288, 4736])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_goal 5 [2084, 2128])).mp certify2084_2128 ht
    · exact (Classical.choose_spec (branch_goal 5 [2084, 2192])).mp certify2084_2192 ht
    · exact (Classical.choose_spec (branch_goal 5 [2084, 2240])).mp certify2084_2240 ht
    · exact (Classical.choose_spec (branch_goal 5 [2084, 2688])).mp certify2084_2688 ht
    · exact (Classical.choose_spec (branch_goal 5 [2084, 4144])).mp certify2084_4144 ht
    · exact (Classical.choose_spec (branch_goal 5 [2084, 4164])).mp certify2084_4164 ht
    · exact (Classical.choose_spec (branch_goal 5 [2084, 4176])).mp certify2084_4176 ht
    · exact (Classical.choose_spec (branch_goal 5 [2084, 4228])).mp certify2084_4228 ht
    · exact (Classical.choose_spec (branch_goal 5 [2084, 4240])).mp certify2084_4240 ht
    · exact (Classical.choose_spec (branch_goal 5 [2084, 4256])).mp certify2084_4256 ht
    · exact (Classical.choose_spec (branch_goal 5 [2084, 4288])).mp certify2084_4288 ht
    · exact (Classical.choose_spec (branch_goal 5 [2084, 4736])).mp certify2084_4736 ht

private theorem checked : E19OutsideTailCombined0.H2 := by
  apply (Classical.choose_spec (cover_goal 6 [] [2084])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact (Classical.choose_spec (branch_goal 6 [2084])).mp certify2084 ht

end E19OutsideTailCombined2

namespace E19OutsideTailCombined3

/- Verify a bounded group of two-intersection outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree

private def tree2068 (α : Type) (reject color : Nat → α)
    (branch : List α → α) : α :=
  branch [
    branch [
    branch [
    branch [
    color 0x958441337547986a0a685a182676074853956a427612213203410,
    color 0x7495a63a869251a0849055183a6265089372648a5614123043210,
    color 0x4a64853173a90430568977829468976056195724a721132205130,
    color 0x94856945a72438340786aa231867086543679a513621123109520,
    color 0xa45824418736093675a806a79255907a481a65745621123034120,
    color 0x32761554367a4049870567a382986a905528697a7812413023140,
    color 0x845a76569342905689071123786375809a4892733614132025410,
    color 0x458763738099a55038247694a731495a8a5641897412216206130,
    reject 7,
    reject 7,
    reject 7,
    reject 7],
    reject 95,
    reject 5,
    reject 5,
    reject 31,
    reject 31,
    branch [
    reject 5,
    reject 5,
    color 0x768a16920739250769821a85758397a04a5318649743251401320,
    color 0x3a94675015a43869a0487782365058764861792597123122a0130,
    reject 95,
    color 0x74569362a8282845a70174596359a06783a78149a614231015320,
    reject 37,
    reject 7,
    reject 7,
    reject 7,
    reject 7],
    reject 5,
    reject 5,
    reject 5,
    branch [
    color 0x569328946470419857a9068532780756473418567421123063120,
    color 0x4545797883641051486099261786a094589352677623132025310,
    reject 5,
    reject 31,
    reject 5],
    reject 95,
    branch [
    reject 7,
    reject 7,
    color 0x454372743980359608716a5797289a06492861a49661231014230,
    color 0xa736149865056208a7478924685a490734576a834612231301520,
    color 0xa8451a639059396785082697a47506a83435286a7621142032410],
    reject 5,
    reject 31,
    reject 5,
    reject 7,
    reject 7,
    reject 7,
    reject 5,
    reject 7,
    reject 5],
    branch [
    branch [
    color 0x26a734898319a680596247925a850876461495374911423307120,
    reject 95,
    reject 17,
    reject 17,
    reject 39,
    reject 39,
    color 0x24573aa83509875290a8215977093458a98a67146514321104320,
    reject 39,
    reject 39,
    reject 39,
    color 0x4a73950667989306785a238518549270686514a27512341102430,
    reject 17,
    reject 17,
    reject 17,
    reject 75,
    reject 53,
    reject 17,
    reject 17,
    reject 17,
    reject 17,
    reject 17],
    branch [
    color 0x8796821a439a03040756818354a540876a5723644a12213695210,
    color 0x85a7415a763297402860962984a49a08593817644651123035120,
    color 0x3894903486a1655a07984251a48546097918537284122317203a0,
    color 0x945574637418a68026074a13297596804832469aa612213093510,
    color 0x394658517697a3643a8702643a8819a07a5763127312245025140,
    color 0x4a5673a2031959480a7458513675806743729a689512213640210,
    color 0x658425447a6860314750a976a343a9085a8395765621132012840,
    color 0x39566545109a7848a7069234a854698a778a34627412213023150,
    color 0x59a4123956038689a6490a487258056a9467a5385621123304120,
    color 0x753591643a88a44a0276936829708697a597a2687812413203140,
    color 0x54a43893678476826950a93175875049681564975612231021430,
    color 0x345767950429683602185839a714a6395a5386797812147203410],
    reject 95,
    reject 17,
    reject 17,
    branch [
    color 0xa48529679148634075908816537567a9493847264612213035210,
    color 0xa96a258a74350753047966271a4549083738415294128311028a0,
    color 0x3a99709a57a152748a06384613703486521364954312241650270,
    color 0x67a613a4924059080587646238a8a054938756147a21123593120,
    color 0x7485399a9a4620356208717a2366370858567149a614231015420,
    color 0x439758680a825aa164079935416673908a4295785a12215064210,
    color 0x52a4254a7a3980710874979618398704a84932a54615123305210,
    color 0x5834a584730596473809561798a479a059a271865612231014230,
    color 0x3589730458921aa5903644a193660473896214784a12251860250,
    color 0x76309a582736274059361a3519837a45628453977512148460210],
    reject 95,
    branch [
    color 0x6a575039147489974a05687356a0678549164728a612312280130,
    reject 95,
    color 0x796832140a258a0567959476a3679580243785629612134804310,
    reject 17,
    reject 17,
    color 0xa61872912a349583a70879356206578941a659848a54321401230,
    color 0x5a6825698712697a0353879a4209487651657894a834231410230,
    color 0x429a3180544297a08596373862550786494651875913712620130,
    reject 95,
    color 0xaa572881796383760a593176a2650987412a65847643421041230,
    color 0x349581a3563069270485769823782509429837457512671041360],
    branch [
    reject 17,
    reject 17,
    color 0x987a0184327592567409336597808756474956184931142260130,
    color 0x5664a4285316897395a706173858570647485926a812213094210,
    color 0x94375361580a896a3489032a9464903a85a842317421652021560,
    color 0x584655a7907238a8402769a286479640516748954631213035120,
    color 0x9660295436418738057296485725789637a918567821134340120],
    reject 95,
    branch [
    reject 17,
    reject 17,
    color 0x64524a40977a75069a49675325193460a85a1263a621132305170,
    reject 17,
    reject 17,
    color 0x8862460aa43136057897683949470268592185644717351590230,
    color 0x4957362304983651087a268916149a70527816a91654132025430],
    branch [
    reject 17,
    reject 17,
    reject 17,
    color 0x64534570a17638a7469a5934852609a4792a71354682321015280,
    reject 17,
    reject 17,
    color 0x445a83711a61a90746339687a607459828a965721652321204530,
    color 0xa694739a5783364280985a47241a6780351863477821215056120],
    reject 17,
    reject 17,
    reject 17,
    branch [
    reject 17,
    reject 17,
    reject 17,
    reject 17,
    color 0x940342893a9250468a743a76867a90145517a3697812513650120],
    branch [
    reject 17,
    reject 17,
    reject 17,
    reject 17,
    color 0x65a04837602854879039341673760a29817289a67821a41561240],
    reject 17,
    reject 17,
    reject 17,
    reject 17,
    reject 17,
    branch [
    ]],
    reject 31,
    reject 7,
    reject 7,
    branch [
    branch [
    color 0x9a569135367a230806587814752497a0678269a4a641512204310,
    color 0x4a73553891307628759608649579a608229746586512314024310,
    reject 7,
    reject 7],
    branch [
    color 0x485697398452aa752409669457831806a1a678956513217023140,
    color 0x4195827a43609859531709647a178a05232658496512364032810,
    reject 127,
    reject 7,
    reject 7],
    branch [
    color 0x9a473893051a47360576841769268097a56283947912512250310,
    color 0x74986a4068375859507641325476018a998741636712312230850,
    color 0x48262a8356a790537409893517664790a1a978266412351031250,
    reject 7,
    reject 7],
    branch [
    color 0x4856505373689a4779a5696a4180a98472836a946421312120350,
    color 0x4893607523a79a822406995a647069a81574316a6421315150320,
    reject 7,
    reject 7],
    branch [
    color 0x463576529437a850590849a475614a802a1249736a21317032150,
    color 0x451a2766a87795534890a934a581508978a953176721342032140,
    reject 7,
    reject 7],
    branch [
    color 0x3448705079a364268a375631958a69487985a4766721312520410,
    color 0x68530694a97237484a75615968a804a17a2786936721359310250,
    color 0x4638562457013a54567a014789607948583596746721312902310],
    branch [
    reject 7,
    color 0x984a597468aa0750634798513962a680771263586712321301240,
    color 0x75a856964980a74875309a432561064a892473866421312302150],
    branch [
    reject 7,
    reject 7,
    color 0x5a8221235a7089a90368586194374680567519a48943241106230],
    branch [
    reject 7,
    reject 7,
    reject 7],
    reject 7,
    reject 7,
    reject 7,
    reject 7],
    reject 95,
    branch [
    reject 31,
    branch [
    color 0x839574a40a219656083471a2983a3078495a23469421512680510,
    reject 127,
    reject 7,
    reject 7],
    branch [
    color 0x493814670638745660a98a5621309387487a3245a412512250710,
    color 0x898327746a59a03598a0636157805687412968549614221401230,
    reject 7,
    reject 7],
    branch [
    color 0x64a318736507295697840594268809573715a8269743112203140,
    color 0x67958358a42669044170272a395096874367458aa928113103620,
    color 0x36404a95642369377861a4762850a984151379249715712250360],
    branch [
    reject 7,
    color 0x59932a040153a6a3579604687a164087592167545a13221749230,
    color 0x634554659780877240a6912984a58a90379231588731221013540],
    branch [
    reject 7,
    reject 7,
    color 0x43607537981a6475a3029927618058a7369134583724621150420],
    branch [
    reject 7,
    reject 7,
    reject 7],
    reject 7,
    reject 7,
    reject 7,
    reject 7],
    reject 95,
    reject 31,
    reject 31,
    branch [
    reject 31,
    reject 31,
    branch [
    color 0x4346a753568019a7690288124969483072a891748723721014360,
    reject 95,
    reject 7,
    reject 7],
    branch [
    color 0x54a3982a64104765570a9a2697881690419278a49767512042150,
    color 0x5483263a68940a6a7580968957107923a9217a63a775121105280,
    color 0x4760a9a6535812408761a94518658094a36984756513232240310],
    reject 95,
    branch [
    reject 7,
    reject 7,
    color 0x865a1475286387369053946182470869528159745991321074230],
    branch [
    reject 7,
    reject 7,
    reject 7],
    reject 7,
    reject 7,
    reject 7,
    reject 7],
    reject 31,
    reject 31,
    reject 31,
    branch [
    branch [
    color 0x563a1678409583a50643787491247a806638274aa715212206510,
    color 0x46385a69590787704a3151a9532748a0657128a65731212206830,
    reject 31],
    reject 95,
    branch [
    reject 7,
    reject 7,
    color 0x34680552a4652074869592a87576a098448967a58993121170320],
    reject 31,
    reject 7,
    reject 7,
    reject 7,
    reject 7],
    branch [
    branch [
    ],
    branch [
    ],
    branch [
    ],
    reject 31,
    reject 31],
    reject 95,
    branch [
    reject 7,
    reject 7,
    branch [
    ],
    branch [
    ],
    branch [
    ]],
    branch [
    reject 7,
    reject 7,
    reject 7,
    reject 39,
    branch [
    ]],
    reject 31,
    reject 31,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7],
    reject 1,
    reject 3,
    reject 1,
    reject 15,
    reject 1,
    reject 31,
    reject 3,
    reject 7,
    reject 1,
    reject 7,
    reject 3,
    branch [
    branch [
    branch [
    color 0x657392a90432541a0685742571989647a379156494a8231108320],
    reject 3,
    reject 7,
    reject 3],
    branch [
    branch [
    ],
    branch [
    color 0x5842a39743021674a46807a852985076463589a7a991231015320],
    reject 127,
    reject 7,
    reject 7],
    branch [
    reject 3,
    reject 15,
    branch [
    reject 7],
    reject 7,
    reject 7],
    reject 3,
    reject 3,
    reject 15,
    reject 15,
    branch [
    reject 7,
    reject 7,
    branch [
    ]],
    reject 3,
    reject 7,
    reject 7,
    reject 7,
    reject 3],
    reject 95,
    reject 1,
    reject 1,
    reject 31,
    reject 31,
    branch [
    reject 3,
    reject 3,
    branch [
    reject 15,
    reject 15,
    reject 7,
    reject 7],
    reject 15,
    reject 15,
    branch [
    reject 7,
    reject 7,
    branch [
    ]],
    reject 31,
    reject 7,
    reject 7,
    reject 7,
    reject 7],
    reject 1,
    reject 3,
    reject 3,
    reject 3,
    reject 1,
    reject 15,
    reject 15,
    reject 15,
    reject 1,
    reject 31,
    reject 3,
    reject 7,
    reject 7,
    reject 7,
    reject 1,
    reject 7,
    reject 3]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2068 : Classical.choose (branch_goal 6 [2068]) :=
  from_color_tree 6 [2068] tree2068 (by decide +kernel)

private theorem checked : E19OutsideTailCombined0.H3 := by
  apply (Classical.choose_spec (cover_goal 6 [] [2068])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact (Classical.choose_spec (branch_goal 6 [2068])).mp certify2068 ht

end E19OutsideTailCombined3

namespace E19OutsideTailCombined4

/- Verify a bounded group of two-intersection outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree

private def tree2208 (α : Type) (reject color : Nat → α)
    (branch : List α → α) : α :=
  branch [
    reject 3,
    reject 3,
    branch [
    reject 15,
    reject 15,
    reject 7,
    reject 7,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    branch [
    reject 2,
    reject 2,
    branch [
    reject 2,
    reject 2,
    reject 2,
    reject 2],
    reject 16,
    reject 16,
    branch [
    reject 7,
    reject 7,
    color 0x639205638789165a48a4917a942587603a4768239415421730210],
    reject 37,
    reject 7,
    reject 7,
    reject 7,
    reject 7],
    reject 4,
    reject 4,
    reject 5,
    reject 16,
    reject 16,
    branch [
    reject 7,
    reject 7,
    branch [
    ],
    branch [
    ],
    branch [
    ]],
    reject 5,
    reject 31,
    reject 5,
    reject 7,
    reject 7,
    reject 7,
    reject 5,
    reject 7,
    reject 5],
    reject 15,
    reject 15,
    branch [
    reject 7,
    reject 7,
    branch [
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    branch [
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    color 0x26a94388595a847014975a234750a962853987a65671123024310,
    color 0x792504a36681947a58495179a47568203657428383132610a9210,
    reject 10,
    reject 10,
    color 0x580083723a98713647691459a6427580323698756812516940210],
    reject 4,
    reject 4,
    reject 39,
    branch [
    reject 6,
    reject 6,
    reject 17,
    color 0x8a3104670147385a99146759a4678520358374a6a726291098210,
    reject 14,
    reject 14,
    reject 39,
    reject 39],
    reject 16,
    reject 16,
    reject 17,
    reject 75,
    reject 53,
    reject 17,
    reject 17,
    reject 17,
    reject 17,
    reject 17],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    branch [
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    branch [
    reject 2,
    reject 2,
    reject 2],
    branch [
    reject 10,
    reject 10,
    reject 10],
    reject 10,
    reject 10,
    branch [
    ],
    branch [
    ]],
    reject 4,
    reject 4,
    branch [
    reject 4,
    reject 4,
    reject 36,
    reject 12,
    reject 12,
    branch [
    ],
    reject 44],
    branch [
    reject 6,
    reject 6,
    reject 17,
    branch [
    reject 14,
    reject 14,
    reject 14],
    reject 14,
    reject 14,
    branch [
    ],
    branch [
    ]],
    reject 16,
    reject 16,
    reject 17,
    branch [
    reject 17,
    reject 17,
    reject 17,
    reject 17,
    reject 64],
    branch [
    reject 17,
    reject 17,
    reject 17,
    reject 17,
    reject 68],
    reject 17,
    reject 17,
    reject 17,
    reject 17,
    reject 17,
    branch [
    ]],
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
    branch [
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    reject 2,
    reject 2],
    reject 4,
    reject 4,
    reject 31,
    branch [
    reject 6,
    reject 6,
    reject 6,
    reject 6,
    reject 6,
    reject 6,
    reject 6,
    reject 6],
    reject 16,
    reject 16,
    branch [
    reject 7,
    reject 7,
    reject 16,
    reject 16,
    reject 16],
    branch [
    reject 7,
    reject 7,
    reject 7,
    reject 18,
    reject 18],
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
private theorem certify2208 : Classical.choose (branch_goal 6 [2208]) :=
  from_color_tree 6 [2208] tree2208 (by decide +kernel)

private theorem checked : E19OutsideTailCombined0.H4 := by
  apply (Classical.choose_spec (cover_goal 6 [] [2208])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact (Classical.choose_spec (branch_goal 6 [2208])).mp certify2208 ht

end E19OutsideTailCombined4

private theorem E19OutsideTailCombined0.checked : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R2.H3 := E19OutsideTailCombined0.main E19OutsideTailCombined1.checked E19OutsideTailCombined2.checked E19OutsideTailCombined3.checked E19OutsideTailCombined4.checked

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R2.H3 := E19OutsideTailCombined0.checked
