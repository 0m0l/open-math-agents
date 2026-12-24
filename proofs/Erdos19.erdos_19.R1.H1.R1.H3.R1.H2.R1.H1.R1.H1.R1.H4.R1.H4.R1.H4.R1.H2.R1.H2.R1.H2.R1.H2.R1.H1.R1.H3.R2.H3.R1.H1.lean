import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R2_H3_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_partial_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R2_H3_R1_H1_R1

private def H1 : Prop := Classical.choose (cover_form_goal 2 3 [162] [322, 560, 578, 704, 2068, 2368])
private def H2 : Prop := Classical.choose (cover_form_goal 2 3 [162] [200, 336, 548, 592, 832, 2564, 2624])
private def H3 : Prop := Classical.choose (cover_form_goal 2 3 [162] [196, 328, 552, 580, 2116, 2128, 2592])
private def H4 : Prop := Classical.choose (cover_form_goal 2 3 [162] [208, 324, 584, 2084, 2096, 2240, 2576])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R2_H3_R1.H1 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 2 4 [] [162])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_form_goal 2 3 [162] ([322, 560, 578, 704, 2068, 2368] ++ [200, 336, 548, 592, 832, 2564, 2624] ++ [196, 328, 552, 580, 2116, 2128, 2592] ++ [208, 324, 584, 2084, 2096, 2240, 2576])) := by
    apply (Classical.choose_spec (cover_form_goal 2 3 [162] ([322, 560, 578, 704, 2068, 2368] ++ [200, 336, 548, 592, 832, 2564, 2624] ++ [196, 328, 552, 580, 2116, 2128, 2592] ++ [208, 324, 584, 2084, 2096, 2240, 2576]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_form_goal 2 3 [162] [322, 560, 578, 704, 2068, 2368])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_form_goal 2 3 [162] [200, 336, 548, 592, 832, 2564, 2624])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_form_goal 2 3 [162] [196, 328, 552, 580, 2116, 2128, 2592])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_form_goal 2 3 [162] [208, 324, 584, 2084, 2096, 2240, 2576])).mp h4 m h4m ht
  have certified := from_cover_form_goal 2 3 [162] ([322, 560, 578, 704, 2068, 2368] ++ [200, 336, 548, 592, 832, 2564, 2624] ++ [196, 328, 552, 580, 2116, 2128, 2592] ++ [208, 324, 584, 2084, 2096, 2240, 2576])
    [0, 0, 0, 4, 4, 4, 32, 32, 32, 0, 0, 0, 0, 16, 16, 16, 0, 0, 0, 0, 0, 0, 0, 32, 32, 32, 0, 32, 32, 32, 32, 32, 0, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 0, 0, 0, 0, 0, 32, 32, 0, 32, 32, 32, 0, 0, 0, 0, 0, 32, 32, 8, 8, 8, 8, 8, 8, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_form_goal 2 4 [162])).mp certified ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R2_H3_R1_H1_R1

namespace RangeProof1

/- Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_partial_tree)

private def tree322 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 15,
    reject 15,
    reject 15,
    color 0x126aa3985189760232734946372a8742a8589467503a7548116509120,
    color 0x695317308576281793458420a91378534a149205687a459a162240630,
    color 0x67295684459393a861837a12387572a497a0591264846584012105630,
    reject 5,
    reject 5,
    reject 5,
    reject 31,
    reject 31,
    reject 31,
    color 0xa94a1209967835618272748356a25647978165a940367954143380120,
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
    color 0x7a321309468a594736528496470a335871925069874965a7121150230,
    color 0x475836927386253a9957a19034a68a98173a20548766456a112104230,
    color 0x24324695637497a857608a573808a79658509a1236436458112104270,
    reject 5,
    reject 5,
    reject 31,
    reject 31,
    color 0x4716a96882a705235013897254a8249a79a14578603a9654134309120,
    reject 5,
    reject 5,
    reject 5,
    color 0x18593a2826a27904690844a2763517651823589670439876115403920,
    color 0x834981627a9547a06a27035768945a398a29834150663416121053270,
    color 0x8997510467aa74813582a0649376328941234a05687a7568162230190,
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
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify322 : Classical.choose (branch_form_goal 2 3 [162, 322]) :=
  from_hybrid_partial_tree 2 3 [162, 322] tree322 (by decide +kernel)

private def tree560 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 17,
    color 0x72648a632695a95249587430178a89314314586973746558021103620,
    reject 113,
    reject 31,
    reject 31,
    color 0x8553142668a467a72982a3749689714970453861a47356a9201103520,
    color 0x62351739a845697a08374784931a68239490a578621546a4201162530,
    color 0x49566489274310a287a5983a105287693186a749537546a7021136420,
    reject 179,
    color 0x7658172625a24183948938507a694378103679a453745645021936120,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 25,
    color 0x7253a58994a6182432a974631294827a337a654896435789001106520,
    reject 121,
    color 0x3284a169435a5832767951589a742989a807613454536779021104320,
    reject 39,
    reject 39,
    color 0x76512a8945a12987398a083462357a4a4371906585634737021465120,
    color 0x93a268137513452192727843678a2954156087a936951a56004498120,
    color 0x871a234a54756a398943531986258697a4965a1087264568102201430,
    color 0x52a62176589749580897418362a489a239a3715466453747001136520,
    color 0x6993547278172a589a5391876a46537815a23069428a633a104401270,
    color 0x29a3587476815792a86543194a492639430158a67456377a021130520,
    color 0x98438597126a94263322734a5a825761465780a935a3185a104708120,
    color 0x624a2989570815453941837a986a237365718a0494357674021136520,
    shareSome 0x46b993825b7674931235248b73638a95725768094a45b967101108230 [(2240, 2), (2624, 10), (2688, 10), (2816, 2), (3104, 2), (3328, 8), (4132, 10), (4164, 10), (4176, 10), (4228, 10), (4240, 5), (4288, 10), (4416, 1), (4612, 10), (4672, 10), (4736, 5), (4864, 11), (5136, 4), (5248, 4)] [exclude, color 0x13864693582742109975487aa57631257a06849a586a72134015230, color 0x738524a1492369596a845978867a4560358719276a1571203102340, exclude, exclude, exclude, exclude, color 0x615a3577496236856383495784215747a13096a8496871202204a50, color 0x785346a6723940a46a8a81474328591569087a31769971202251640, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x715a936a30848917235a484a93638752576084892a5971201256130, color 0x7835458219a890463a31267547a81993674a85a93246a1206207310, color 0x9314a89652a78123474560797659a135768094a5764892183015320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x7587380949a01432656455287699123a7924a87061548a2a132610430,
    color 0x159224814a6562479834a59a3289863a23075896476934a8101305120,
    color 0x921a871456a074952286a4068859431635209847a38265a5137730210,
    color 0x543795814388a062773a418635979a635a94756281564769102201430,
    shareSome 0x8559261b37898a345134763876194287b04561923963b447102206580 [(2308, 10), (2336, 10), (2368, 4), (2564, 4), (2816, 10), (3076, 11), (3104, 4), (3136, 10), (4116, 10), (4132, 10), (4176, 9), (4228, 10), (4288, 9), (4356, 10), (4368, 10), (4384, 10), (4612, 7), (4736, 10), (4864, 10), (5136, 11), (5152, 11), (5184, 10), (5248, 11)] [exclude, exclude, exclude, exclude, color 0x14383565a897407630a673972358452a97810682a61671254012430, exclude, exclude, exclude, exclude, color 0x7356496823568a863aa89741579214a72309589a741571205201360, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2a46438612563957407590952478327a50894189a42891813072360, exclude, color 0x2133865586574969527a92387264460913a78597a83871401403120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x29a772653584793834a148975a68429980346a125341865a102106370,
    color 0x72458a693025a697426841439a2932715358609744a385a9101153620,
    color 0x5719792a32696450142a336871784a52408a736598a6246a109358210,
    shareSome 0x5817a257318b269844725b36aa369153a0295764896b588b102403710 [(2564, 10), (2624, 9), (3136, 6), (3200, 3), (4132, 6), (4164, 11), (4240, 6), (4288, 11), (4356, 9), (4672, 9), (4864, 10), (5124, 3), (5184, 6)] [exclude, exclude, color 0xa9161925437206735623498429a58a46571903637589584a10a8120, color 0xa147394578230716349658a49a42868659a72385697671201205140, color 0x496658357a5421a018a02732986723a746809163798871254013450, exclude, exclude, reject 0, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, reject 0, color 0x6126084a2038958454a796954827385167490a34578a91231730120, color 0x35897421a58316a0a4762394875426406759836a1954a1203987120, exclude, branch [
    color 0xb45a9a8380746694768122b19576875ab947ab957912204501a20,
    color 0x6a5895947083a65376525416832a6b8174941a987812103302a50,
    color 0x7b163638a07b173a85615ab96a8465729032a75bb552218803210,
    color 0x89526b465b36b435967647a93379a410825713ab7412105302160,
    color 0x7859a4367b5695b437a5ba4973a29780416ba8297412203301250], exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0xa3368742597942a47821456836a54715208a169732538968106105240,
    color 0x874a91828491a962556036457a325637836570984a748995121304120,
    color 0x14423796592a863376596347526a47952071a9483a384278101502160,
    shareSome 0x129647b355b4237859aba358965148b290486a317b896448102a01250 [(3088, 3), (3328, 2), (4116, 11), (4164, 10), (4240, 11), (4288, 7), (4356, 2), (4368, 6), (4384, 6), (4864, 6), (5152, 8), (5376, 7)] [color 0x5414783423075676298563143a69846528a39781a97a71205901240, exclude, color 0x1a9a34588653726527986465249739a6170458496a1482103701320, color 0x2743951a3865a6378561947126a86483a705295a897571204402310, exclude, exclude, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x829371564b40a68574ba658b396275a431b9a7628a749178103301450 [(3104, 2), (3136, 2), (3200, 2), (4116, 2), (4132, 6), (4288, 2), (4368, 10), (4384, 5), (4416, 6), (4672, 2), (4736, 2), (5152, 8), (5184, 11), (5248, 6)] [color 0x6949143823a46536877521a97356895739048241873871202501460, color 0x73a047a02467196837862a21368a164a835907564379a1251850420, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x69425414625139860728a87a9327289a5370859645637458101374120,
    color 0x8765829649a9a5802a567468734156939a547120842a3517131034260,
    color 0x7a6345143a515836759974a823826978269710a34948a668102204150,
    color 0xa94523a85477389476116942a21765923769a05848264568103502310,
    color 0x575278438a89316194a9a6372a65478867195034239648431022051a0,
    color 0x37324596114256085906845795893a64689a231077638a92124087150,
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
private theorem certify560 : Classical.choose (branch_form_goal 2 3 [162, 560]) :=
  from_hybrid_partial_tree 2 3 [162, 560] tree560 (by decide +kernel)

private def tree578 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 31,
    reject 31,
    reject 31,
    reject 53,
    reject 53,
    reject 53,
    color 0x851462a27384a019564792645387a96829817546a0367aa3351907120,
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
    reject 17,
    color 0x75a483518234206a2130a39627485a729549a16457803a56916809120,
    color 0x7aa88236320493179547636597a8094a863246958176545702114a230,
    color 0xa759258185482976936704a31905867457182a9046346764132031250,
    color 0x59361a8786a4137963a759743822934a8a28045691746584021120630,
    color 0xa85a29397363428041913786a955748a38612745a0965475012416230,
    reject 17,
    color 0x983614a2736149260873455487a301735892590876478665152091230,
    color 0x98548629a358423a734606517309aa3748927a490856547a112015230,
    color 0x725469038347489763a95a32805184926168025379a5a695112610740,
    reject 17,
    reject 17,
    color 0x1338275946a89763968515407a9234638a7a9485062a4865112204130,
    color 0x87659a245407416328a153670895a1794420839a756974a6126380210,
    color 0x6382a5245a9756287103785924a9a78269a4617850318646134039120,
    color 0xa42347076245a893189638217604a6a5172308967543a997115580320,
    color 0x794762a25439403a83a05358679367854a6854712096845a121106230,
    color 0x18675a493652a467408397028563a948584593107a297475112203160,
    color 0x255367a36a4980873104216987a4731a9a46957320898378125026510,
    reject 17,
    reject 17,
    reject 17,
    color 0xa3168205024513398a7429358a675a4928a1947650363775681490120,
    color 0xa23587568139044a37929463a8054a978981540a27676587121026130,
    reject 17,
    reject 17,
    reject 17,
    reject 17,
    reject 17,
    color 0x28a355673793a26249043a681078179631752608a9462598148041230,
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
private theorem certify578 : Classical.choose (branch_form_goal 2 3 [162, 578]) :=
  from_hybrid_partial_tree 2 3 [162, 578] tree578 (by decide +kernel)

private def tree704 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 31,
    reject 31,
    reject 31,
    reject 31,
    color 0x7918a2635443019a226a59873875a94871a495603593a464021378120,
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
    color 0x79615a73421382853a64835925947a69714685a036584748001a97120,
    color 0x49913a8163648273023a5487626758a78546a91036a539a7124095120,
    color 0x9643342068317a872459a8960537815362075968456a9789121170230,
    color 0x47182a3094a821968a7350768a96987537945062a56471a6132210430,
    color 0x274216087845a3465a736759895a678a589216403a391484102139270,
    color 0x9819241667354786a35a52734806598a2358097647a869731210a9120,
    color 0x539489762784a26240a307598984365782314096a62394a6151103250,
    color 0x59a331a68774182839767250a948423a646190a874756396521045120,
    color 0x296a5432a7786a96451357098a483571308742a698391487102163250,
    color 0x63257a95674823974a6a4930812578293306978548456789101145620,
    color 0x7953604428281984a9235897641876316325a470927a3497101635280,
    color 0xa9675044657a363788543902665a39413802945a71935798112270160,
    color 0xa385269598709a20812437a56723485389a5247015749847161103960,
    color 0x2451a908709514a256776a924838a356936597804348a548121760120,
    color 0x43a825978a9a276485a306987984561167203495a1735457102613280,
    color 0x6a5498a7838357375251709a6932a14170935284648693941422108a0,
    color 0x82254a794538960731375a62858936a64a37892011a67978104621450,
    color 0x4167a2852a957129640643a98258936a7375968049364787101543120,
    color 0x824624775a5938962303859677194a8439a12750669a2417101534280,
    color 0x524830776467293864a65203779a854a290134586864a998112350170,
    color 0x52642959763a658971407386aa16283837a0541292385978104412560,
    color 0x71682a45974543856a4390627687439259317608a5798168102231540,
    color 0x3582983a795a67823164a7230765421426307895a2786995115064810,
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
private theorem certify704 : Classical.choose (branch_form_goal 2 3 [162, 704]) :=
  from_hybrid_partial_tree 2 3 [162, 704] tree704 (by decide +kernel)

private def tree2068 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0xa325542689314979681046a970218346a35786a4974a8367215013520,
    reject 31,
    color 0xa423418168597a035649836095a9154685276a80359a3767212031240,
    color 0x931357a56298417206842458a69a86491764083a5569a747213015320,
    color 0x5448316a6972845750823a0789463a47917a53068359a667121203140,
    reject 31,
    reject 31,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    color 0x8518374973246412a0a9384356980a716357608546a29796211057230,
    color 0x7547a49236a98930123687065872a645994385a078536458211104320,
    color 0x84481a2532a6607397392453974a07385165067846a94867211105230,
    color 0x688759717329a423545a629a80313a4983540a8973546794161067520,
    reject 31,
    reject 31,
    color 0x3245894230749a7965836a9083473156a2605987486a5757112160230,
    reject 31,
    reject 31,
    reject 31,
    color 0x2a3498653422659685077384a0279284a407568939a37585111103620,
    color 0x949682a4a83830612327492305978a27596647a035734676511105420,
    color 0x5144873360927a694639a160758872a147406835935a849a122250310,
    color 0x67873849a42462915502a30568796a73825768094a59748931110a230,
    color 0x192a5245760a06494a136498370367918257089647598a46312815230,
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
private theorem certify2068 : Classical.choose (branch_form_goal 2 3 [162, 2068]) :=
  from_hybrid_partial_tree 2 3 [162, 2068] tree2068 (by decide +kernel)

private def tree2368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0x93127aa58375603645884673290a45937610749582968a57211042130,
    color 0x2575136842385943980967042a985171a7693058434675841210a6320,
    color 0xa51964764527a34373429506883a9465316089a729738a67211025140,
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
    reject 0,
    reject 0,
    color 0x493738658a9170a8260216453a7a912544567890375a6957121093820,
    color 0x85a948a16752904875043786913a9763694128a05a624569133051270,
    color 0x745957861436897a0a29360588245a3432a87061939a7428112034750,
    color 0x5a43757698436937218264a908a62744309a56871638a587211105320,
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
private theorem certify2368 : Classical.choose (branch_form_goal 2 3 [162, 2368]) :=
  from_hybrid_partial_tree 2 3 [162, 2368] tree2368 (by decide +kernel)

private theorem validatedRange1 : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R2_H3_R1_H1_R1.H1 := by
  apply (Classical.choose_spec (cover_form_goal 2 3 [162] [322, 560, 578, 704, 2068, 2368])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 2 3 [162, 322])).mp certify322 ht
  · exact (Classical.choose_spec (branch_form_goal 2 3 [162, 560])).mp certify560 ht
  · exact (Classical.choose_spec (branch_form_goal 2 3 [162, 578])).mp certify578 ht
  · exact (Classical.choose_spec (branch_form_goal 2 3 [162, 704])).mp certify704 ht
  · exact (Classical.choose_spec (branch_form_goal 2 3 [162, 2068])).mp certify2068 ht
  · exact (Classical.choose_spec (branch_form_goal 2 3 [162, 2368])).mp certify2368 ht

end RangeProof1

namespace RangeProof2

/- Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_partial_tree)

private def tree200 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 3,
    reject 3,
    reject 3,
    reject 31,
    color 0xa36125789a60389417659540a9768874215087a364365287321240190,
    color 0x1a915684347575309680a2743866827429736850a567a983112204510,
    reject 97,
    reject 97,
    reject 97,
    reject 15,
    reject 15,
    reject 15,
    color 0x529628a73a04739858563647309a13547498172564a968a7012164230,
    color 0x25a11704547843a68769a9840362586326750981a1597a8a213320740,
    color 0x27628a353467a6984485151a9828967190425763a4375695012103480,
    reject 97,
    reject 97,
    reject 97,
    color 0x8a58912a7563614717938427658a03746a34082955269324124035170,
    reject 97,
    color 0x8798432a1952957a753461a630489a6585612980a7446564132071230,
    color 0x28851944367927435603a71908564a657675801393975a3a212108240,
    reject 97,
    reject 97,
    color 0x9364192a6088267538571a945364567458279a10373a9857012134260,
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
    color 0x2a79a483476092451653a2356098774695029a748987a486131150230,
    color 0x183a6375976025418794a54380a96a92580795a2656471a9132210730,
    color 0x2574a930534848625385669a207a6848a09163742734a896112170350,
    reject 97,
    reject 97,
    color 0x28748a124566708993754169a572069785a03468241653a5132301470,
    reject 97,
    color 0x93796255804246a94512782410739a683350978647348a17116830520,
    reject 97,
    color 0x748a20467a943978365a23690575274192065a8438356196112130870,
    reject 97,
    color 0x8a97692674859138257431325a049671a35097864364a7a4121056820,
    reject 97,
    color 0x4a57306149a653793689684a0257324291046a73559147a7182250180,
    reject 97,
    color 0x39a5a464668142168732308759a7984825017a946a597674132205130,
    color 0x1432985766a0547362a523a79802758485062791aa982696134801430,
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
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify200 : Classical.choose (branch_form_goal 2 3 [162, 200]) :=
  from_hybrid_partial_tree 2 3 [162, 200] tree200 (by decide +kernel)

private def tree336 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 15,
    reject 15,
    reject 15,
    color 0x922a197837a958612864263548a83a597a41307963654775501063120,
    color 0x136526094a78584793468925307936aa780413562a476881112250490,
    color 0x5a3674212760821a99348a59884956a19085a36473564748201735120,
    color 0x2543571886371a79a29533489a76a945898a145602746579201024130,
    color 0x4857a9287302246a86735629480a934821a5794363647535011169720,
    color 0x6995784152a82a8483742a65279296a341a6950873657447301036120,
    reject 31,
    reject 31,
    reject 31,
    color 0x8771594a4656512a638932687a4298514987a305635674a8201034120,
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
    color 0x7a96a417579a38512896024256a328497104987564356765301834120,
    color 0x4a395670759a84316654913078a263498a62805471547697122810530,
    color 0x5134769823a747609986487a539a6276501243a98453a618211205470,
    color 0x689214272a75a1387596a495832a1942834a890153457653601064720,
    reject 31,
    reject 31,
    color 0xa59269174707968365a370184234581283406a7594a83954122830610,
    reject 31,
    reject 31,
    color 0x5982576726998a434a2586740a31a35263098675487a5916111340820,
    color 0x24a8a69189592a46691743578861a734532708a697853476102035210,
    color 0x128280493506a35436756a3787a5184a7423895068697445112960210,
    color 0x4587861a2941269376224a378829534361a5840973547667901035120,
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
    reject 0,
    reject 0,
    reject 0]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify336 : Classical.choose (branch_form_goal 2 3 [162, 336]) :=
  from_hybrid_partial_tree 2 3 [162, 336] tree336 (by decide +kernel)

private def tree548 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 17,
    reject 113,
    color 0x359a46752308a2987796a572148842a6584a051974735668031194320,
    color 0x746a4207a19956817381623a986043547172a8356819a786205532140,
    color 0x81a5637819a9a03283291783546264758476a51935796a56204407120,
    color 0x5184a271659138427684625079a36987479a640854756398231035120,
    color 0x2675a815a3262034147a6937a54829627a58947650357634918809120,
    color 0x754a8799638a9034228a3612950848415346157a947653532011a6720,
    color 0x67122518a06495872369a7423688935a753a8719647635a8041340120,
    color 0x3886792a27423a95760945a8602924578451a0876476536a131034120,
    reject 7,
    reject 7,
    reject 7,
    reject 119,
    color 0x3aa51248542983906a267912a675697286975814a6734547031105320,
    reject 25,
    color 0x7397a26126834580969288492506aa53427389576564735a141073120,
    reject 121,
    color 0x2573579a68a431829a2389421578967a419643785753464a001105320,
    color 0x2a31968279aa5391258736245780998a6721708a36754383541046120,
    color 0x8491172572445a8692a63a357980464376978321592a7656105301240,
    color 0x29375a1282a6438011348769325a4759241769583819a498006647120,
    color 0x8335a1274287603240667a49523428697986475037a5485a119908120,
    color 0x7982a494135352a70586363a1089783576a1652a84964597102461230,
    color 0x722518496486a907547a281395a2086921559746a57634a4031138720,
    color 0xa78325a314764927a59839831460a65371a2695746498546102501230,
    color 0x733a8129485a259702765496218249a63569478314763565001134720,
    color 0x61a47951a82860719355248a63756472998765403a38594721490a120,
    color 0x98a32a73720192465785249186a3896527156980a6547346041153720,
    color 0x42a58739549639021778a29534a8687a369276854645a76a101104230,
    color 0x9416421553796507818a3a3876964a82737564a298a93478102204510,
    color 0x19729841647a42835273a560429a8836275365874a97638a101509120,
    color 0xa72a4829956064758768a356079346a9559012a879573484131130260,
    color 0x1aa9419287527310972869524a68058724a568a794756368431035120,
    color 0x28629537358130526579a7a948373649889417a6564875a6102104230,
    color 0xa39a5672358427a65981703965485346a296478a14619878102103250,
    color 0x7217203a419459a7256489834a60265938a358674a64156a107853120,
    color 0x8723a0714a5493a2776433568096493515824967a9851495102168230,
    shareSome 0x26a5893135bb8492a4737a45806b74915928b751338a795b102103240 [(2576, 4), (2624, 9), (3076, 6), (3088, 10), (3136, 4), (3200, 6), (4144, 6), (4164, 6), (4176, 11), (4228, 6), (4288, 6), (4356, 6), (4416, 6), (4672, 6), (4736, 6), (4864, 6), (5152, 7)] [exclude, exclude, color 0x4a313461210873a85426a7939a826779568403695a8935214705120, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, reject 0, exclude, color 0x61450a8a2675a984483567093845179741328692734a81201796250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x155732669722305830a4a937865a943867689a4056a59298114407130,
    color 0x1995a4248a623078174313607598479656729548a7a6948610253a210,
    color 0x123643776945a82876543089a7272159a954a361886245a8101503670,
    shareSome 0x92763523725398687b4b41a750963947559ab8431451a84b102801270 [(3076, 2), (4164, 2), (4176, 11), (4240, 11), (4356, 6), (4368, 6), (4384, 6), (4624, 10), (4864, 6), (5124, 10), (5136, 1), (5248, 9)] [exclude, color 0x851936a4459a76675239570861a58478243169a3824941201703250, color 0x93518aa42a3109897658204a2963856513879a67453497241076120, color 0x2834a714a45756984306958a5a29649561a32881697671203302140, color 0x25a41443960a7682340168755a7984857362a167859671203351240, reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, exclude, exclude, exclude, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0xa3b54256a745693978312b967059571ab36189b4273b2a68104201350 [(3088, 11), (4116, 4), (4164, 7), (4176, 8), (4240, 8), (4288, 8), (4356, 8), (4624, 8), (4672, 7), (4736, 8), (5124, 10), (5152, 8), (5376, 4)] [color 0x6475a597148a6396782319a40542385a346971a6978872101302650, exclude, color 0x147385a223685934547a630996814a96824a1549a78672106501230, color 0x6954852735a4a681130a89747491857453692a98765471203302610, color 0x82a1386a910294a876459a826429751937450a57643487361053120, exclude, reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x6132a3972458924615471475a8902a65378378564974a395106803120,
    color 0x52379489584840a264a353607599561786721a38461a94a6102731250,
    color 0x8579534734824a361a7426a890359a6741672a9589618768102205130,
    color 0x356498374592a70879a18675290741a65654083a9a82549a113064370,
    color 0x916756438a4839587412875360aa784255a32719659a7443102206180,
    color 0x2673276841a58938560439a6107a579235978062449a7592112054830,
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
private theorem certify548 : Classical.choose (branch_form_goal 2 3 [162, 548]) :=
  from_hybrid_partial_tree 2 3 [162, 548] tree548 (by decide +kernel)

private def tree592 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 31,
    reject 31,
    reject 31,
    reject 31,
    reject 31,
    color 0x489a35a72642671aa49872935537896530689471a3745669201103420,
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
    color 0x7539410a53716528947a43296628a45678594a013463759a201163720,
    reject 39,
    reject 39,
    reject 39,
    color 0x6849215523715a70a6789836493a8623a406985175634797021143520,
    color 0x9362a14287a54286469178932472598790864135a6573485501107620,
    color 0x947882529343a865a23a3296779a52846817a90535367457101604120,
    color 0x789569231a04a73185342a4a528678521358096749a45786106179320,
    color 0x3a64270956407325a8653459837136894982a74055846aa8112710230,
    color 0x8a674190a50926587378696543526a47814a235094379a19211230760,
    color 0x764a3257984268a524a96892135968a27a03968753547657101103420,
    color 0x8774a26535923a874598318394643189a90a45726167455a102201730,
    color 0x862314273586549757a46738975341841095683a296a3498201102670,
    color 0x3719751046864a9354656087aa695878a9520714387459a4132230160,
    color 0x86285a0635a95782a29647a260317293530586794493a519111370820,
    color 0x962982637156547848a35a369573496530149278a7a9357a102801260,
    color 0x7a56a59680a14975368438097238764973024856147631821221305a0,
    color 0x85962a36472568a2059792834974a283a487096153467548101153620,
    color 0x76623a9428a192739a580879152425786308967a137456a8401164320,
    color 0x8149523634a16379756276a839542a83409178a56a685458201704120,
    color 0x14a497535736186794886a2752764932108364a9586a5398201302170,
    color 0x678a4589a4921373a462658798976a23a069478153756494201105320,
    color 0x81796586834a5412436a2247a0992356736097584a549659131078120,
    color 0x6522a08978476215a897519244973a285734096a15634749301163520,
    color 0x2651290867948673376943a08a831547a03849512814a5a9122450760,
    color 0x234976a72898346a974167038321695495180732a482a9a8151052460,
    color 0x82813a4369628769735a567843794a87a412530965a64347102901280,
    color 0x369284a53526488592378a9168172a41604597a232569393107701580,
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
private theorem certify592 : Classical.choose (branch_form_goal 2 3 [162, 592]) :=
  from_hybrid_partial_tree 2 3 [162, 592] tree592 (by decide +kernel)

private def tree832 (α : Type) (reject color : Nat → α)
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
    color 0x5293689478a154336704836590aa5367120875694671947a122108230,
    color 0x147a970a86562a9384a29308745985317879605a25647145132210630,
    color 0x2874371135849a79406a6589071546a520a46387996a836a122305210,
    color 0x2a36a9373898626857212047a5992854a97a564834567357101143620,
    color 0x968a397a283256582644028794529a765a71490383467574101153620,
    reject 31,
    reject 31,
    color 0x25681403904779a139347a2686974828a1567940384935a6126380120,
    reject 31,
    reject 31,
    reject 31,
    color 0x736296a5828159362a712a940789387254016395a4756357801134620,
    color 0x98a19484a55162462972587907623a86704398a153754675301163420,
    color 0x63359287a92574403a486723594a6879a17456803486a978211509120,
    reject 31,
    color 0x858235760a972342a671a64928392a865376958047984569111340720,
    color 0x265820a49047365a897375896639584167842530a526a478111430290,
    color 0x265430a67459813871897a065618374924018a635a963484122390270,
    color 0x3a49582398655a467860217a9a934821753a098466547348201163520,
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
    reject 0,
    reject 0,
    reject 0]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify832 : Classical.choose (branch_form_goal 2 3 [162, 832]) :=
  from_hybrid_partial_tree 2 3 [162, 832] tree832 (by decide +kernel)

private def tree2564 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0x2974a11635839a246570338570983695450987a415786aa7122401230,
    color 0x158547467a64a9327099362150a5621783069857a94a58a7213301420,
    color 0x182469435653109837a6a920875a48296a45980377536439211074120,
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
    color 0x5791367a84a42075359829a431065829a10a687544753648231106720,
    color 0x14a2985670730a197a669245380357a28350869748734a8a211645120,
    color 0x41785067a34325568499328106a65a98130689754763a425122940710,
    reject 31,
    reject 31,
    color 0x3a27a85209985213769434127086a8397a24a78917654334651160520,
    color 0x896a284573a942708654036485937168a265a37099a36774112091280,
    color 0x5473195740129a868768a03294562537a37085964a5437942118a0120,
    color 0x6735a0428674236a42923086951254a98597083465986a84117310720,
    reject 31,
    reject 31]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564 : Classical.choose (branch_form_goal 2 3 [162, 2564]) :=
  from_hybrid_partial_tree 2 3 [162, 2564] tree2564 (by decide +kernel)

private def tree2624 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 7,
    reject 7,
    reject 7,
    reject 39,
    color 0x85a976103469957a463987451a41583243758a6095387a47212630210,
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
    reject 32,
    color 0xa53457244058963076485937a7986a472186a950397a6238211602140,
    reject 8,
    reject 8,
    reject 8,
    color 0x378a59457678698a458430962956a4794a81305722435aa7121023160,
    reject 40,
    color 0x667454377486859a2a273985085a297230859a4165932698111203470]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2624 : Classical.choose (branch_form_goal 2 3 [162, 2624]) :=
  from_hybrid_partial_tree 2 3 [162, 2624] tree2624 (by decide +kernel)

private theorem validatedRange2 : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R2_H3_R1_H1_R1.H2 := by
  apply (Classical.choose_spec (cover_form_goal 2 3 [162] [200, 336, 548, 592, 832, 2564, 2624])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 2 3 [162, 200])).mp certify200 ht
  · exact (Classical.choose_spec (branch_form_goal 2 3 [162, 336])).mp certify336 ht
  · exact (Classical.choose_spec (branch_form_goal 2 3 [162, 548])).mp certify548 ht
  · exact (Classical.choose_spec (branch_form_goal 2 3 [162, 592])).mp certify592 ht
  · exact (Classical.choose_spec (branch_form_goal 2 3 [162, 832])).mp certify832 ht
  · exact (Classical.choose_spec (branch_form_goal 2 3 [162, 2564])).mp certify2564 ht
  · exact (Classical.choose_spec (branch_form_goal 2 3 [162, 2624])).mp certify2624 ht

end RangeProof2

namespace RangeProof3

/- Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_partial_tree)

private def tree196 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 3,
    reject 3,
    reject 3,
    color 0x711548292946a4831573282675a099a382496a847546733a051076120,
    color 0x259284a55a38394764376168029a59a456703984264387a8112170350,
    color 0xa587581a2a491623492763492686528936381947a3467549001035120,
    color 0x986114a25a382379a2170765a32492487a58945760363845514098120,
    color 0x96143812495a62a8278395327069a4986a1764583356748a501074120,
    color 0x527139a267989a84a43582876a01a7259136957484367585101046320,
    reject 15,
    reject 15,
    reject 15,
    color 0x53851784a29698a12246a692a054772643876198a475634a301035120,
    color 0x71a25786465313a82356964390a7843758925471697a6598102014230,
    color 0x1a612508932458921867a3249a78365a9a46935873746549001573120,
    color 0x1a62517979342346a421046832a5795a6789857460363935815089120,
    color 0x926a86523845457a176935418063a347521839476a476973102018250,
    color 0x42a738958a5256a29368064719289a41719047a863647575031164320,
    color 0x265443096a335862795a88270a914a793a79816354367598241150620,
    color 0x916915a0a3734682820394853a725487656817493378967a201465120,
    color 0x4a54872619323874753063608975a1934a89872a416564a9102651230,
    color 0x7a62495362498132856a32789654038a9525394a645763a4101087120,
    color 0xa1936521a86425a8760593760459837642894a3154873a59102731260,
    color 0x6a4772584922183a59068182593491a5235789a4635476a6001134720,
    color 0x9146a4852a3275906a2837296456829a7784569033756a35114078120,
    color 0x9734893682915aa2684218670955a2367530719a84567376041153420,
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
    color 0x4623193a54a8a21489a276356097881469389524a7956468101075230,
    color 0x72846931238a1a960542898a75420532946319a686547345751073120,
    color 0x23745840476315a23859a305697169587697123849a76496102814250,
    color 0x9485a729685a530829734306598a713451a6430788269473121106250,
    color 0x54921563a367698263a5748a05974a938872194361784638102041250,
    color 0x188779293644251859264254937a0a365973758643a578641010a3120,
    color 0x97132a7658458429a65043059783857a9792a8361196348a102631250,
    color 0x7a1424847858567a35658206a37325694620398471a749a6112930150,
    color 0x451823687a23246a739538709a29a5678791584636978496101045120,
    color 0xa7293167524148a552490460789239528363678545849a891013a7120,
    color 0x4362a65a58356247920783509861896a589a214737a39418101943250,
    color 0x166489283a024856375570a193638a67479230845573a895112470260,
    color 0x123236a978443976a80849750a3467381a57284195947668162015230,
    color 0x1236a7196a45232139057842a96a59764894657039a87375815048120,
    color 0x493278419573647562a165702a88a372968a59431246899a103051470,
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
    reject 0,
    reject 0,
    reject 0]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify196 : Classical.choose (branch_form_goal 2 3 [162, 196]) :=
  from_hybrid_partial_tree 2 3 [162, 196] tree196 (by decide +kernel)

private def tree328 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 15,
    reject 15,
    reject 15,
    color 0x46522379a95885a7338246403579a34679786421596a487a011106230,
    color 0x5935964a2a60642854378780429a684a237089516a957387211130540,
    color 0x5227a54976989374a61831a673836573805612a94a386584012105270,
    reject 101,
    reject 101,
    reject 101,
    reject 31,
    reject 31,
    reject 31,
    color 0x6847a52379524a8a49732068a959862967a0853143567453011146720,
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
    color 0x83659a2414a3470263647876958a07851250678949a714a8132105230,
    color 0x3943a7687a061549887a9981023a585466a7052495147656132210730,
    color 0x3827657a72588a9309260a61897456756194a2803a426514311035270,
    reject 101,
    reject 101,
    reject 31,
    reject 31,
    color 0x6951a3843a747618509951a780243972709648a35382548a216203610,
    reject 31,
    reject 31,
    reject 31,
    color 0x7a64927926557348248a58610a42952a330879654486a315111930720,
    reject 101,
    color 0x4253a648492968706a278190635365729738150a45892413113074260,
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
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify328 : Classical.choose (branch_form_goal 2 3 [162, 328]) :=
  from_hybrid_partial_tree 2 3 [162, 328] tree328 (by decide +kernel)

private def tree552 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 17,
    reject 111,
    reject 111,
    reject 31,
    reject 111,
    color 0x17793890863642a438725a410865471920164357a4a57351521620980,
    color 0x7a874913269512a74a5086385270996a814305896a756498321403120,
    color 0x64a972a8675982614435815039276349a318a57469853a5a021130820,
    reject 147,
    color 0x13752605980672a345842a953867469816a94570393a479a121470120,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 111,
    reject 25,
    reject 111,
    reject 111,
    reject 111,
    reject 39,
    reject 111,
    reject 111,
    reject 111,
    color 0x89439a57248a41760257017693a585763513a89260468438213019270,
    color 0x98435298157751a6334682736a095736416892745a578169012240830,
    reject 111,
    reject 111,
    color 0x298134943857562a96a984a0715a51352738a096456743a7172068210,
    color 0x251a5696730a258438779430a657a49910435762897438841216201a0,
    color 0x39485a2993a0164237857470a8496175826708594816a5a7132510230,
    color 0x84255926687093a7414571a9805266a957098463234187a7132130450,
    reject 111,
    color 0x981a26a375245704a6457834519201963307589643986747121608a20,
    reject 111,
    color 0x87452931a989a075356a83260a7841456749620585674164132201930,
    color 0x1a769345368825417590863920497462480a59673736a8a8112203510,
    color 0xa447628937876038a5498031527354a2915a680479675a15112209630,
    color 0x641627095048a953258a443298a161a37357869043a547a9121860520,
    color 0x17298205403a3864168a536875937a94657a92308953749a112460210,
    color 0x59a6280852773485a4668349027a31994037615a875a613a123140520,
    color 0x456428a79633705879612395860a94258027a93412748a93151104760,
    reject 111,
    reject 111,
    reject 111,
    color 0x935754a602a5817147882109a368349392708654aa964747123620510,
    color 0x5436329a89a75237890a32680151a641687950a436458745121076920,
    reject 111,
    reject 111,
    reject 111,
    reject 111,
    reject 111,
    color 0x695743658824109478a24739056384a13265a70899736a58121023140,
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
private theorem certify552 : Classical.choose (branch_form_goal 2 3 [162, 552]) :=
  from_hybrid_partial_tree 2 3 [162, 552] tree552 (by decide +kernel)

private def tree580 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 31,
    reject 31,
    reject 31,
    reject 181,
    color 0x7a68231870259284a59474289a66a95729645a8733746534011560120,
    color 0x8573a6121944937a1a067a59824284756984567037a86334215608120,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 121,
    color 0x86455410324923a56728971268a972a63a97805345637418011374520,
    reject 39,
    reject 39,
    reject 39,
    color 0x1a54213a768a966390892865437497582876495035397a38211704120,
    reject 39,
    color 0x8157428a96473a983a526269a104729376468395a4675394011350820,
    color 0x29513271a62473986379898a354606354865492178a62775105401230,
    color 0x26a31828a3565a795294649721a4897239453678a7654337001148620,
    color 0x6453397783a42519856910286a798427a1786594374563a6201103520,
    color 0x24876a2a695934728634501826959482a517934a66457319101305720,
    color 0x8aa214233954479687306a9758a343871a92657844791668102105230,
    color 0x519316872a30a9427395a850a9436a439874608757845278211250130,
    color 0x2485a28413075761943a5690754a39486765089a1763a898122160240,
    color 0x76241a255397934845897803642a892533758a691463756910110a720,
    color 0x1397459184a387a6598437405632aa32756268794567416a102201830,
    color 0x148957833567634845a79605a23712456a2617893946a793102201850,
    color 0x86591a963586a2954177203568a3784962314789a7a354a8102203160,
    color 0x72254065a49a693268349148a237053a612368754a754683101175920,
    color 0x261984774905a731481363065898a539795306a74a8964671225a0210,
    color 0xa956743140997865367837026a558a3246230784914539451122801a0,
    color 0x2993478874a153a4675380615a2a43269718a6395356745a201108720,
    color 0x1492a36658a782415967130579894736aa2789465a395447102503210,
    color 0x8262604791358436375139074a6689574973a0851a7198a4122580260,
    color 0x244a2097a37685931746580134a3674a8869305717851918122560240,
    color 0x5336aa47995182869234208753a8453672749856a2547978101604130,
    color 0x6a297215374154a62a98489a632703789253687548359476101503120,
    color 0x6a296242890473568345a3605975917a65907a283a382415111730260,
    color 0x246120883693579a573a480751651678a67a5083445a6978122340210,
    color 0x72563971654829a4291420657a84a82379784a53661a5958103306120,
    color 0x2a8453736794289475a8704153681946312a678956385a6a102901240,
    color 0x2493864a178053578091a46759365481a835a74099364895122706210,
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
private theorem certify580 : Classical.choose (branch_form_goal 2 3 [162, 580]) :=
  from_hybrid_partial_tree 2 3 [162, 580] tree580 (by decide +kernel)

private def tree2116 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 31,
    color 0x53a49738569618a0762502473989284734a1579068645a17121024530,
    color 0x851347a962573250a69241608a59467813478a095a896767213014320,
    color 0x59a827597a3419022834a6294808215a6768405a94736514131067320,
    color 0xa5624897623875a453793681504475a9840a689739432a37211106250,
    color 0x1349453387a68086490a59126477a69512657a30827a3857215012340,
    color 0x6449375a380952362a7a3561870976438270869458546957211104230,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 0,
    reject 0,
    reject 0,
    color 0x17a86381326524088932aa97204495a377a6945385347645511076120,
    reject 32,
    reject 32,
    color 0x13a25a4146507347a60762980439328a5370698545498a65211879120,
    color 0xa8519383276819209a524432a09679478a66740834367564151053120,
    color 0x37246294516941a8719a5350768a379545074a39865874a9122830210,
    color 0x7217619650a596843648a430275a2573835078964354a9a4211830120,
    color 0x3551397264aa47478028403a596764839a18693756958268121205140,
    color 0x79a813936455086763a0225174a3883a215658704547a9a7121204630,
    color 0x2377419367298a3052936a4285065a42845809763a687368111054920,
    color 0x1a4970869303762458a58231794614257457689034538676211950a20,
    color 0x74382569735640a614045a178399834a75279a80689a7668212015240,
    color 0xa5998763174a28648135a20473994a56240859763651988621a305120,
    color 0x246765298639244912a3a054678549a8378a50692a385285117730140,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2116 : Classical.choose (branch_form_goal 2 3 [162, 2116]) :=
  from_hybrid_partial_tree 2 3 [162, 2116] tree2116 (by decide +kernel)

private def tree2128 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 31,
    reject 31,
    color 0x9583739462568209a172465a0a14856147a603589648a957213014320,
    color 0xa31642875432950a3617945639074a63596508a718976a57212014230,
    color 0x23735489654860a74a6a09285739258548613907a9574367211103420,
    color 0x25374389849750a67505a697419a568136a248907416a267213012350,
    color 0x344569615a8973857a47038a6962743235798601aa835967122201540,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 32,
    reject 32,
    color 0x9764a310865398465a2307698419a63192340a758a25745a211870260,
    reject 32,
    color 0x9a75741136443085a859306871a579434789a20568367489212206310,
    color 0x1867a02459082567931a6983458763a927a384601a349776512410250,
    color 0x5782510163583a63a143069876a89757a2960485397364a9212470210,
    color 0xa7a98132650395275349672403887a94240586793387a689111640520,
    color 0x3154892247aa637986a41508786a1499a483502672758479123065310,
    color 0x6343a0596238564758754960a981534187094263aa729879211180250,
    color 0x543721a95a16871834530968795463a8a20934657763a467212809210,
    color 0x945627aa082647a763973089559163819a80352478739a43211150260,
    color 0x24380491273846679425a09737958a13567a098248672482115530610,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2128 : Classical.choose (branch_form_goal 2 3 [162, 2128]) :=
  from_hybrid_partial_tree 2 3 [162, 2128] tree2128 (by decide +kernel)

private def tree2592 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 7,
    reject 7,
    color 0x74954186a53062108a389275627a985549831a7065679467123304120,
    color 0x53a6874074283587525094a61a518966394071a82419a717123620350,
    color 0x21453687849a2570aa5706913568139936872054aa397857124406210,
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
    color 0x6986202a183596971a80735248459a63146a08597a574657123340120,
    color 0x71a9233886305430125a786944569289a58471603947a348125607120,
    color 0x8132376565394290646a791089a58732450a98731738a5a8124401260,
    reject 8,
    reject 8,
    color 0x7769404209531a28784953a768357949a3286450158a61a8213610270,
    color 0x5547866274a03974536072a582a987624a815609362a8489113302170,
    color 0x7a35864896204760a82a415375293145a43268907657a923112905610,
    color 0x663057a44a529678a2507683945897232984015a62958489113320170]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2592 : Classical.choose (branch_form_goal 2 3 [162, 2592]) :=
  from_hybrid_partial_tree 2 3 [162, 2592] tree2592 (by decide +kernel)

private theorem validatedRange3 : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R2_H3_R1_H1_R1.H3 := by
  apply (Classical.choose_spec (cover_form_goal 2 3 [162] [196, 328, 552, 580, 2116, 2128, 2592])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 2 3 [162, 196])).mp certify196 ht
  · exact (Classical.choose_spec (branch_form_goal 2 3 [162, 328])).mp certify328 ht
  · exact (Classical.choose_spec (branch_form_goal 2 3 [162, 552])).mp certify552 ht
  · exact (Classical.choose_spec (branch_form_goal 2 3 [162, 580])).mp certify580 ht
  · exact (Classical.choose_spec (branch_form_goal 2 3 [162, 2116])).mp certify2116 ht
  · exact (Classical.choose_spec (branch_form_goal 2 3 [162, 2128])).mp certify2128 ht
  · exact (Classical.choose_spec (branch_form_goal 2 3 [162, 2592])).mp certify2592 ht

end RangeProof3

namespace RangeProof4

/- Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_partial_tree)

private def tree208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 3,
    reject 3,
    reject 3,
    reject 31,
    reject 31,
    color 0x91377281867a4362919a55a48594386a5263408973465768012057210,
    color 0x62874831a953317a7692a938475a9546854169780a245625201064130,
    color 0x29658139738a9a14576823857a0a2796446715a9343576a4021063120,
    reject 133,
    reject 15,
    reject 15,
    reject 15,
    color 0x2954130837528a192763aa243788a694241658793a693598001745120,
    color 0x8658170979566a97834752340a83284421a305697a463591112240680,
    color 0x325a216767a9197307895865482946a9304a5861746357a5021184320,
    color 0x81a73891465953a76273a793845246398146507892a45695201024130,
    color 0x7862162aa95481392398535074aa386579a6734814537657021106920,
    color 0x68a497233a96264a4179573156a547619a20578433785985102013260,
    color 0x7482159a285a715336290498627a3692551689a37374659a401074120,
    color 0x5267a8314371a659954a22489769487391406785aa864376201053120,
    color 0x7945926a357342a88a36767183983a19421a908754646556102041230,
    color 0x49a251876a83864a8473213059629657a6a5419833645797021130420,
    color 0x862aa729516749853970443a79837655209683a14438a568102531270,
    color 0x7a23a2857496804146589316a2a769384976a30513645795021137820,
    color 0x87539201450a1497382693845a289647a146859039753a451266a0120,
    color 0x2a5279667983844689a150a83734512a3541067983657494021135620,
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
    color 0x4334897276081729495a61a65049a31582506987487a6968132150230,
    color 0x32a92a93560784125685717a8047468937408965a5147648132610230,
    color 0x7946146063a1823a93875908315287427598046a343a67a5152270610,
    color 0x54752a68678387494620713a94532156a306598749a356a9121103820,
    color 0x72398a366455604215a07a892148a57132589a6046748547132109630,
    color 0x9a46869a458593a2627051742a3237619305978648746978101134520,
    color 0x2954982754987a0663014476857381a36185a27096a7951a132305240,
    color 0xa783250460152194365653498873564184a6937029678a7a172280150,
    color 0x786a257a6344055760915428a983274942367a801a948789191102650,
    color 0xa78431276231245a690485a3972976a85350967848a97698101653120,
    color 0x46717829358892633475a5a96936a782a340659811954368102041270,
    color 0x98a832464a75268a376475908169834760219453a4579619112350280,
    color 0x328a35257647961685445a67943985a241903a7867a84368102013250,
    color 0x5263417a6978a28394616759a39876545a209378148a5378102051260,
    color 0x492378715586a97236565832a59a2381a28034976a782993104061450,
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
    reject 0,
    reject 0,
    reject 0]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify208 : Classical.choose (branch_form_goal 2 3 [162, 208]) :=
  from_hybrid_partial_tree 2 3 [162, 208] tree208 (by decide +kernel)

private def tree324 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 15,
    reject 15,
    reject 15,
    color 0x18812a7934a2692a7a730725648096489324390a74765396511058120,
    color 0x86a558399106629383457271405a642354970a836a864913112240850,
    color 0x843542a75a29291869376a8510391875a176a45933657471201034620,
    color 0x17412a37368553206293098526a47a852748946750368375911098120,
    color 0xa891123a39508a927462827085a69276356137a494567363401745120,
    color 0x7538a247698a24655a0291728369432a883a574963657446011103520,
    reject 31,
    reject 31,
    reject 31,
    color 0x1aa994276185734368025748a699564827846950351a438621705a120,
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
    color 0x17825961269571834982a4a572093468a256a98733475645401036120,
    color 0x283a854069049367553891659374a9273a6476805a568274211120830,
    color 0xa254759293462738a85a36708546341594609873a8769a38112106250,
    color 0x63861247570a9a322a74335068995a4764982357129854a4101198260,
    reject 31,
    reject 31,
    color 0x163154786379a483290a796258452a467794586038a67348211095120,
    reject 31,
    reject 31,
    color 0xa2715829a45271a663094543078929362873578647493a49101635120,
    color 0x7a546828560934722458a3059871a7453a2347968239a418111930250,
    color 0x894523917a094765358754308a6657324630a472917439a8112260150,
    color 0x698a4794a87315532062705198a4382977154683a3657418201a34620,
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
    reject 0,
    reject 0,
    reject 0]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify324 : Classical.choose (branch_form_goal 2 3 [162, 324]) :=
  from_hybrid_partial_tree 2 3 [162, 324] tree324 (by decide +kernel)

private def tree584 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 31,
    reject 31,
    reject 31,
    reject 31,
    reject 149,
    color 0x748a93629851592a52a3102a7862867a8561074933756467041143520,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 113,
    reject 39,
    reject 39,
    reject 39,
    reject 113,
    reject 39,
    reject 39,
    reject 113,
    reject 113,
    color 0x672935a96804298a816a814736546571a28975403a347974012513260,
    reject 113,
    color 0x6317a495267049a385a2478092a561859356097844a61775123810320,
    color 0x48266325a957847035948351a74903467763a0285a895697112016240,
    color 0x6829742885439670a596a45a9083567a315692074a73563a112014280,
    reject 113,
    reject 113,
    color 0x614526a795a83490782905493867134751783a4068652a3a213016290,
    color 0xa71598204867645a83574634a906759290317865a1a63752122931840,
    color 0x5a648945a903674138a93072486738228190657a48a64176215210530,
    color 0x94182a54729561737a53463809a42765930789654348a7a9121608120,
    color 0xa9849525a832536962758307689437a461072a35929a7413111640280,
    color 0xa59837423958740a516498a675035677a239068146782364214013250,
    color 0x7813a5936a75494538724650879935a97168032a42468389121026150,
    reject 113,
    reject 113,
    reject 113,
    color 0x56a74898763450371862134098aa3691527a49068962a798215012530,
    color 0x1a5a2946883740629402783951a47a8495687a3013756478121035620,
    reject 113,
    reject 113,
    reject 113,
    reject 113,
    reject 113,
    color 0x36829598783a02724a81572609327394793a160855137496146041a20,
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
private theorem certify584 : Classical.choose (branch_form_goal 2 3 [162, 584]) :=
  from_hybrid_partial_tree 2 3 [162, 584] tree584 (by decide +kernel)

private def tree2084 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0x859374613615236071978524a90a29843648309757a58347124025610,
    shareSome 0x235637a047b9853167615a08b241245786ba80473876a585123420610 [(2816, 9), (3328, 9), (4144, 10), (4164, 9), (4176, 9), (4288, 9), (4368, 3), (4416, 1), (4612, 5), (4640, 1), (4672, 9), (4736, 11), (5124, 11), (5184, 9)] [color 0x14a59a28743570586069348a385a6972169a0469847461231032150, color 0xa5324198769854647a53a069257a381628907498674461231032150, exclude, reject 7, exclude, reject 0, exclude, exclude, exclude, color 0xa9986234601a4395387547102616a7820576845a879842314210530, exclude, color 0xa65958493228436730a78203949725a1568074789157a1126105630, exclude, color 0x9a3853746a2645a856680497726514a04973582987a841123120360, exclude, exclude, color 0x6368753a4074a296975a06589a45165240937819284291213810360, exclude, exclude, exclude, color 0x372897252546a965704a3209847a3251a40769695878a1134031520, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x36845a07470a29395642785164aa29581193687044a86968123120350,
    color 0x153483976a1536209476a24a37097648398540a612874967125021530,
    color 0x93147a836455238a795256a407852679341709638863a967121024150,
    color 0x84415375613a36940756a3298707289539a5078619862a67124021430,
    color 0x859431a36457269a740243870a992874516798053a358657121023140,
    color 0x8a56348a029571476459620a83112956837906854967a448123320710,
    color 0x24859965a45837073961365072a1638a53a48169772a9867124021450,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 0,
    color 0x96544a30680735198476598a65751792484392a06a8264a7213210350,
    color 0x913a45317645864a38596a327809482795a760854a892654121027130,
    color 0x89479a20630584257a3684637a9194837278396055169876112a10240,
    shareSome 0xb698193a7535a91b2742045267908a72b351457a975643ab631046120 [(4416, 8), (4640, 2), (5136, 2), (5152, 11), (5184, 8), (5376, 3)] [reject 32, reject 32, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x426856a93659a5287a703503748871435734280969a41687112106250,
    color 0x268a52813a083243756a95604781795647043652a43a9145112970380,
    color 0x81a3938574628916396403529a047a25973758064574a87a121025130,
    color 0x75a182694a74639a26403365809145678803451799278437121805260,
    color 0x38949a042186a518775a3975046637524506493284a19885213260170,
    color 0x314738668a5a4297639265974302a5384591a70867846a84121025130,
    color 0x2a586429374a958323170673a901489567a67805496a4858125016230,
    color 0x8a245933765762a04650a306859148a979482037636714a9112718250,
    color 0xa935812127a2a6134076420a385869574457680933945737816409120,
    color 0x4a4237067098245736839186a746358a95829360797a3586112510240,
    color 0xa825709469a742869837641893a3a6514826a75091746549312510230,
    color 0x4a5676953219a04736837249a806258795184036a8736583121025190,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2084 : Classical.choose (branch_form_goal 2 3 [162, 2084]) :=
  from_hybrid_partial_tree 2 3 [162, 2084] tree2084 (by decide +kernel)

private def tree2096 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0x84457328a69367a509576361089a69521239470a812a8757124013460,
    reject 31,
    color 0xa3281a40406825756a9971583138547695437a8028769435123920610,
    color 0x6314847561325a890795095a37629587aa729480386a3137124021450,
    color 0x14754638634a92098673a8075298a452371a580965a97667121023140,
    color 0x9471579a615530842830a356879a369754623a7088a36167124201450,
    color 0x24415a65697967a83a0a85310129387735840269a7983667124025410,
    color 0x345651817a9073585a99a04868324167394a68025297454a213602710,
    color 0x9524836178349a073891637a525386a647a092581a657957124021430,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 0,
    reject 0,
    color 0x48328624a59896a72730a275940a73185306579845913a97116104620,
    color 0x8aa5782437623769a948350689754266903154a7839a8446121105320,
    reject 32,
    color 0x6392461a476a803758a4580394821673a219840759781417213502a60,
    color 0x96795231a765234654a3057981a8469874095a263a2694a4118807210,
    color 0x3648946852a927054253a5a279389231730576984978a4a7116108620,
    color 0x3953704647026498378a6568727a915816295a304a835498121120370,
    color 0x216750aa6905a89416535468772853498a13427064876a74123320150,
    color 0x2531a795367934879806a2890463a25481a607259852a787141046130,
    color 0x86523474732a21659678a3940a82a967445680973a984698115013520,
    color 0x68426473529a318944a0375809a862597031a586436a7471121506320,
    color 0x38a952826096193476757604aa2685489403a251714a89a7123510360,
    color 0x473381254275093758468079a95a16329346a7058a95438a116602410,
    color 0x439689245961547a607273a802713a4870a362945a458672112803910,
    color 0x3a254681a240987780659734a639514432879650a76a5886112503210,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2096 : Classical.choose (branch_form_goal 2 3 [162, 2096]) :=
  from_hybrid_partial_tree 2 3 [162, 2096] tree2096 (by decide +kernel)

private def tree2240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 31,
    reject 31,
    color 0x7614289506a1539a74a280765925876685071943a4a68987123340120,
    color 0x95373121694756a628024a68397379a848457a90684a3167125041520,
    color 0x452832a9685196a69707a94328473a114365a78097348637125014520,
    color 0x84716054685a479183590478a2695372a7130956459a62a7213320180,
    color 0x945a57648a79362a023168904792138153860497a8376a67125031520,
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
    reject 32,
    reject 32,
    color 0x687495847520936a3953028a74673853791a650421a47653112204180,
    color 0x216a3653540758a94a590278632a94779418a60357395446121803120,
    color 0x924360aa30648229a614512789383925736597804798a678115540a20,
    color 0x478a1343a78957732604658091389a56a529018348923a95121064270,
    color 0x73436a2a8592857984817093a6913a5824a9603575347665112074210,
    color 0x843916837937a752465972a4026a483461508a937a435878121056120,
    color 0x9a7386a5a705718424906178a187436852946103a4296556123309270,
    color 0x2943775054696789232a809756a528445028a31671762486113340190,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7,
    reject 7]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240 : Classical.choose (branch_form_goal 2 3 [162, 2240]) :=
  from_hybrid_partial_tree 2 3 [162, 2240] tree2240 (by decide +kernel)

private def tree2576 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 7,
    color 0x3a8592165763a94250a406983731856241873095a8537a97214401260,
    color 0x134365758250a9860929a86437891352457138a063a765a7214401290,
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
    color 0xa517295a749248606353608591746a84386a210799a83468211037250,
    color 0xa5840327653268761a253a049845a93914073a5869817648124790120,
    reject 31,
    reject 31,
    reject 8,
    color 0x99a63862478a167975a320856549a28578a1309466543718211054320,
    color 0x98a6426509246a9770537085985743a53278a0461563144a112318290,
    color 0x973a424725897a548616509326a912726a85049737486a82113360410,
    reject 31,
    reject 31]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2576 : Classical.choose (branch_form_goal 2 3 [162, 2576]) :=
  from_hybrid_partial_tree 2 3 [162, 2576] tree2576 (by decide +kernel)

private theorem validatedRange4 : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R2_H3_R1_H1_R1.H4 := by
  apply (Classical.choose_spec (cover_form_goal 2 3 [162] [208, 324, 584, 2084, 2096, 2240, 2576])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 2 3 [162, 208])).mp certify208 ht
  · exact (Classical.choose_spec (branch_form_goal 2 3 [162, 324])).mp certify324 ht
  · exact (Classical.choose_spec (branch_form_goal 2 3 [162, 584])).mp certify584 ht
  · exact (Classical.choose_spec (branch_form_goal 2 3 [162, 2084])).mp certify2084 ht
  · exact (Classical.choose_spec (branch_form_goal 2 3 [162, 2096])).mp certify2096 ht
  · exact (Classical.choose_spec (branch_form_goal 2 3 [162, 2240])).mp certify2240 ht
  · exact (Classical.choose_spec (branch_form_goal 2 3 [162, 2576])).mp certify2576 ht

end RangeProof4

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R2_H3_R1.H1 :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R2_H3_R1_H1_R1.main RangeProof1.validatedRange1 RangeProof2.validatedRange2 RangeProof3.validatedRange3 RangeProof4.validatedRange4
