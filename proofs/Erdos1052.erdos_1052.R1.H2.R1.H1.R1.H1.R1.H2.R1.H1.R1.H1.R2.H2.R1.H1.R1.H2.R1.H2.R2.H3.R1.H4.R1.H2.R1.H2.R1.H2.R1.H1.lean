import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Exclude 23 smaller windows after 3061. -/
namespace H4Block1041Light

open Finset
open scoped BigOperators
open private TernarySound.Refuted from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block0 : TernarySound.Refuted 12 8 88 (23954681437562219316032086149666904203080618351788032,14954789881112833289624346610687437539053533036556423,[67280893, 6152191, 524287, 31231, 6143, 3061, 127, 73],67280893,6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block1 : TernarySound.Refuted 12 8 88 (2006549624214362338468719330194863876419003541584501805154304,1252679053173813481931687162602055336230215081398426577092203,[100646911, 49217527, 38273023, 524287, 31231, 3061, 191, 127, 43],100646911,6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block2 : TernarySound.Refuted 12 8 88 (19936524472945204105901622994601800365410153285025792,12446274214752735748955943244021223226912697612730773,[49217527, 38273023, 524287, 31231, 6143, 3061, 191, 127, 43],49217527,6) := by
  refine TernarySound.refuted_of_closed (fr := [(2006549624214362338468719330194863876419003541584501805154304,1252679053173813481931687162602055336230215081398426577092203,[100646911, 49217527, 38273023, 524287, 31231, 3061, 191, 127, 43],100646911,6)]) ?_ ?_
  · intro s member
    obtain rfl := List.mem_singleton.mp member
    exact block1
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block3 : TernarySound.Refuted 12 8 88 (51275092949715253887580139425650555531393813322924032,32010788956537844563348784021848000913488919228620303,[98435053, 524287, 31231, 6143, 3061, 191, 127, 73, 43],98435053,6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block4 : TernarySound.Refuted 12 8 88 (302714368013611412269494233299583214890778624,188983093889888755160076408597196728112311379,[28601983, 6152191, 524287, 31231, 6143, 191, 127, 43],28601983,6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block5 : TernarySound.Refuted 12 8 88 (266303784718234604047777825337314200527044608,166252144687756401984704483331212281262288851,[25161727, 6152191, 524287, 31231, 3061, 191, 127, 73, 43],25161727,6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block6 : TernarySound.Refuted 12 8 88 (356039880171066384998274341444792695576854528,222273950512411202533003636124262463922016211,[33640447, 6152191, 524287, 31231, 6143, 3061, 127, 73],33640447,6) := by
  refine TernarySound.refuted_of_closed (fr := [(23954681437562219316032086149666904203080618351788032,14954789881112833289624346610687437539053533036556423,[67280893, 6152191, 524287, 31231, 6143, 3061, 127, 73],67280893,6)]) ?_ ?_
  · intro s member
    obtain rfl := List.mem_singleton.mp member
    exact block0
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block7 : TernarySound.Refuted 12 8 88 (520902776664451810912605781936692547874193408,325197051060030866883860813503579877317574251,[49217527, 524287, 31231, 6143, 3061, 191, 127, 73, 43],49217527,6) := by
  refine TernarySound.refuted_of_closed (fr := [(51275092949715253887580139425650555531393813322924032,32010788956537844563348784021848000913488919228620303,[98435053, 524287, 31231, 6143, 3061, 191, 127, 73, 43],98435053,6)]) ?_ ?_
  · intro s member
    obtain rfl := List.mem_singleton.mp member
    exact block3
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block8 : TernarySound.Refuted 12 8 88 (405069601889497662416154321984675873306968064,252882966158635637035480129751769592708562899,[38273023, 6152191, 524287, 31231, 6143, 3061, 191, 127, 43],38273023,6) := by
  refine TernarySound.refuted_of_closed (fr := [(19936524472945204105901622994601800365410153285025792,12446274214752735748955943244021223226912697612730773,[49217527, 38273023, 524287, 31231, 6143, 3061, 191, 127, 43],49217527,6)]) ?_ ?_
  · intro s member
    obtain rfl := List.mem_singleton.mp member
    exact block2
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block9 : TernarySound.Refuted 12 8 88 (322796034759289111403109049625850436141449216,201519989627441425491189189523410619109581363,[16777183, 11184127, 31231, 6143, 3061, 751, 191, 73],16777183,6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block10 : TernarySound.Refuted 12 8 88 (526410810888013550196010923485239262564057088,328635712324789435752609656736382062820781707,[18238903, 16777183, 6143, 3061, 751, 191, 127, 43],18238903,6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block11 : TernarySound.Refuted 12 8 88 (530785824669414485580774839114467121232347136,331367012327703036522849159748527460962908203,[18390487, 16777183, 31231, 6143, 191, 127, 73, 43],18390487,6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block12 : TernarySound.Refuted 12 8 88 (825509777914615338426557938862446867642318848,515361754876733426345637871291372909999298227,[28601983, 16777183, 31231, 6143, 751, 191, 127, 43],28601983,6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block13 : TernarySound.Refuted 12 8 88 (28861976075317549245064885668855939072,18018392461695170797970122256606225869,[16777183, 31231, 6143, 3061, 751, 191, 127, 73, 43],16777183,6) := by
  refine TernarySound.refuted_of_closed (fr := [(526410810888013550196010923485239262564057088,328635712324789435752609656736382062820781707,[18238903, 16777183, 6143, 3061, 751, 191, 127, 43],18238903,6),
    (530785824669414485580774839114467121232347136,331367012327703036522849159748527460962908203,[18390487, 16777183, 31231, 6143, 191, 127, 73, 43],18390487,6),
    (825509777914615338426557938862446867642318848,515361754876733426345637871291372909999298227,[28601983, 16777183, 31231, 6143, 751, 191, 127, 43],28601983,6)]) ?_ ?_
  · intro s member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl
    · exact block10
    · exact block11
    · exact block12
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block14 : TernarySound.Refuted 12 8 88 (10583684265175849768655707006184718336,6607342361188339814063815386408583213,[6152191, 524287, 31231, 6143, 3061, 191, 127, 73, 43],6152191,6) := by
  refine TernarySound.refuted_of_closed (fr := [(302714368013611412269494233299583214890778624,188983093889888755160076408597196728112311379,[28601983, 6152191, 524287, 31231, 6143, 191, 127, 43],28601983,6),
    (266303784718234604047777825337314200527044608,166252144687756401984704483331212281262288851,[25161727, 6152191, 524287, 31231, 3061, 191, 127, 73, 43],25161727,6),
    (356039880171066384998274341444792695576854528,222273950512411202533003636124262463922016211,[33640447, 6152191, 524287, 31231, 6143, 3061, 127, 73],33640447,6),
    (520902776664451810912605781936692547874193408,325197051060030866883860813503579877317574251,[49217527, 524287, 31231, 6143, 3061, 191, 127, 73, 43],49217527,6),
    (405069601889497662416154321984675873306968064,252882966158635637035480129751769592708562899,[38273023, 6152191, 524287, 31231, 6143, 3061, 191, 127, 43],38273023,6)]) ?_ ?_
  · intro s member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · exact block4
    · exact block5
    · exact block6
    · exact block7
    · exact block8
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block15 : TernarySound.Refuted 12 8 88 (19240179684462488544150737670031540224,12011551023043703194462931561479100461,[11184127, 524287, 31231, 6143, 3061, 751, 191, 73],11184127,6) := by
  refine TernarySound.refuted_of_closed (fr := [(322796034759289111403109049625850436141449216,201519989627441425491189189523410619109581363,[16777183, 11184127, 31231, 6143, 3061, 751, 191, 73],16777183,6)]) ?_ ?_
  · intro s member
    obtain rfl := List.mem_singleton.mp member
    exact block9
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block16 : TernarySound.Refuted 12 8 88 (31376589234999958884399844663159160832,19588253422805809279937499444118959829,[18238903, 524287, 6143, 3061, 751, 191, 127, 43],18238903,6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block17 : TernarySound.Refuted 12 8 88 (8110884987399168072219302805765095424,5063585606437849088809556354164768411,[4714777, 524287, 31231, 6143, 3061, 191, 127],4714777,6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block18 : TernarySound.Refuted 12 8 88 (11059315881620170580496093306396082176,6904276903048524615184645945478391853,[6428671, 524287, 31231, 6143, 3061, 751, 191, 127],6428671,6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block19 : TernarySound.Refuted 12 8 88 (31637360874710230607280389790948655104,19751051909471514766385343698553413941,[18390487, 524287, 31231, 6143, 191, 127, 73, 43],18390487,6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block20 : TernarySound.Refuted 12 8 88 (16502572917105098288084014230637903872,10302476219868233279261734421749696669,[9592783, 524287, 31231, 6143, 3061, 751, 127],9592783,6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block21 : TernarySound.Refuted 12 8 88 (5363841196394290156281601395378880512,3348620553113127509864929748522685169,[2338603, 699007, 31231, 6143, 751, 73],2338603,6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block22 : TernarySound.Refuted 12 8 88 (1720311112718174232640286097408,1073981994575321184609485529043,[524287, 31231, 6143, 3061, 751, 191, 127, 73, 43],524287,6) := by
  refine TernarySound.refuted_of_closed (fr := [(28861976075317549245064885668855939072,18018392461695170797970122256606225869,[16777183, 31231, 6143, 3061, 751, 191, 127, 73, 43],16777183,6),
    (10583684265175849768655707006184718336,6607342361188339814063815386408583213,[6152191, 524287, 31231, 6143, 3061, 191, 127, 73, 43],6152191,6),
    (19240179684462488544150737670031540224,12011551023043703194462931561479100461,[11184127, 524287, 31231, 6143, 3061, 751, 191, 73],11184127,6),
    (31376589234999958884399844663159160832,19588253422805809279937499444118959829,[18238903, 524287, 6143, 3061, 751, 191, 127, 43],18238903,6),
    (8110884987399168072219302805765095424,5063585606437849088809556354164768411,[4714777, 524287, 31231, 6143, 3061, 191, 127],4714777,6),
    (11059315881620170580496093306396082176,6904276903048524615184645945478391853,[6428671, 524287, 31231, 6143, 3061, 751, 191, 127],6428671,6),
    (31637360874710230607280389790948655104,19751051909471514766385343698553413941,[18390487, 524287, 31231, 6143, 191, 127, 73, 43],18390487,6),
    (16502572917105098288084014230637903872,10302476219868233279261734421749696669,[9592783, 524287, 31231, 6143, 3061, 751, 127],9592783,6)]) ?_ ?_
  · intro s member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact block13
    · exact block14
    · exact block15
    · exact block16
    · exact block17
    · exact block18
    · exact block19
    · exact block20
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block23 : TernarySound.Refuted 12 8 88 (2293608151014147823351709564928,1431889274542591243518001879123,[699007, 31231, 6143, 3061, 751, 191, 73],699007,6) := by
  refine TernarySound.refuted_of_closed (fr := [(5363841196394290156281601395378880512,3348620553113127509864929748522685169,[2338603, 699007, 31231, 6143, 751, 73],2338603,6)]) ?_ ?_
  · intro s member
    obtain rfl := List.mem_singleton.mp member
    exact block21
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block24 : TernarySound.Refuted 12 8 88 (1882653399043332138856165146624,1175331700296822177252329822407,[573763, 31231, 6143, 3061, 127, 73, 43],573763,6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block25 : TernarySound.Refuted 12 8 88 (93575798819012931065756854681337856,58419034328136590293335687112193143,[131071, 91621, 74167, 6143, 3061, 191, 43],131071,6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block26 : TernarySound.Refuted 12 8 88 (25787857258327784807179698590114633442914205696,16099251052540268722846786778807993852934297391,[524287, 388111, 131071, 100447, 91621, 6143, 3061],524287,6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block27 : TernarySound.Refuted 12 8 88 (49186434284835404981955907039860979924992,30706943053213733552132299253668303530193,[388111, 131071, 100447, 91621, 6143, 3061],388111,6) := by
  refine TernarySound.refuted_of_closed (fr := [(25787857258327784807179698590114633442914205696,16099251052540268722846786778807993852934297391,[524287, 388111, 131071, 100447, 91621, 6143, 3061],524287,6)]) ?_ ?_
  · intro s member
    obtain rfl := List.mem_singleton.mp member
    exact block26
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block28 : TernarySound.Refuted 12 8 88 (73207716144871300438259954663979132911616,45703506399241518484817218387021736663857,[388111, 149503, 131071, 91621, 6143, 3061, 43],388111,6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block29 : TernarySound.Refuted 12 8 88 (188625232265096931912076809436397568,117758853521908728391664287760516287,[149503, 131071, 91621, 6143, 3061, 191, 127, 43],149503,6) := by
  refine TernarySound.refuted_of_closed (fr := [(73207716144871300438259954663979132911616,45703506399241518484817218387021736663857,[388111, 149503, 131071, 91621, 6143, 3061, 43],388111,6)]) ?_ ?_
  · intro s member
    obtain rfl := List.mem_singleton.mp member
    exact block28
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block30 : TernarySound.Refuted 12 8 88 (966892836975952157046711779328,603634451985539428761291555553,[100447, 91621, 6143, 3061, 191, 127],100447,6) := by
  refine TernarySound.refuted_of_closed (fr := [(49186434284835404981955907039860979924992,30706943053213733552132299253668303530193,[388111, 131071, 100447, 91621, 6143, 3061],388111,6)]) ?_ ?_
  · intro s member
    obtain rfl := List.mem_singleton.mp member
    exact block27
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block31 : TernarySound.Refuted 12 8 88 (1261673482081395360071147323392,787668832878997266888719876929,[131071, 91621, 6143, 3061, 191, 127, 73, 43],131071,6) := by
  refine TernarySound.refuted_of_closed (fr := [(188625232265096931912076809436397568,117758853521908728391664287760516287,[149503, 131071, 91621, 6143, 3061, 191, 127, 43],149503,6)]) ?_ ?_
  · intro s member
    obtain rfl := List.mem_singleton.mp member
    exact block29
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block32 : TernarySound.Refuted 12 8 88 (2058732970957815065290834182144,1285282342715193333315116488147,[149503, 131071, 6143, 3061, 751, 191, 127, 61, 43],149503,6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block33 : TernarySound.Refuted 12 8 88 (2626762823349790339820257542144,1639909986555127816230165384397,[190753, 131071, 6143, 3061, 191, 73, 61, 43],190753,6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block34 : TernarySound.Refuted 12 8 88 (10553064078233962989748224,6588385326350284637378893,[100447, 6143, 3061, 751, 191, 127, 61],100447,6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block35 : TernarySound.Refuted 12 8 88 (13770420664047885443137536,8597033790059017767637549,[131071, 6143, 3061, 751, 191, 127, 73, 61, 43],131071,6) := by
  refine TernarySound.refuted_of_closed (fr := [(2058732970957815065290834182144,1285282342715193333315116488147,[149503, 131071, 6143, 3061, 751, 191, 127, 61, 43],149503,6),
    (2626762823349790339820257542144,1639909986555127816230165384397,[190753, 131071, 6143, 3061, 191, 73, 61, 43],190753,6)]) ?_ ?_
  · intro s member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · exact block32
    · exact block33
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block36 : TernarySound.Refuted 12 8 88 (7792088011254147091267584,4864662702713088103183573,[74167, 6143, 3061, 751, 191, 61, 43],74167,6) := by
  refine TernarySound.refuted_of_closed (fr := [(93575798819012931065756854681337856,58419034328136590293335687112193143,[131071, 91621, 74167, 6143, 3061, 191, 43],131071,6)]) ?_ ?_
  · intro s member
    obtain rfl := List.mem_singleton.mp member
    exact block25
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block37 : TernarySound.Refuted 12 8 88 (9625804764414942627495936,6009482134713226166647999,[91621, 6143, 3061, 191, 127, 73, 43],91621,6) := by
  refine TernarySound.refuted_of_closed (fr := [(966892836975952157046711779328,603634451985539428761291555553,[100447, 91621, 6143, 3061, 191, 127],100447,6),
    (1261673482081395360071147323392,787668832878997266888719876929,[131071, 91621, 6143, 3061, 191, 127, 73, 43],131071,6)]) ?_ ?_
  · intro s member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · exact block30
    · exact block31
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block38 : TernarySound.Refuted 12 8 88 (3281233048855160203247616,2048461996149668377452589,[31231, 6143, 3061, 751, 191, 127, 73, 43],31231,6) := by
  refine TernarySound.refuted_of_closed (fr := [(1720311112718174232640286097408,1073981994575321184609485529043,[524287, 31231, 6143, 3061, 751, 191, 127, 73, 43],524287,6),
    (2293608151014147823351709564928,1431889274542591243518001879123,[699007, 31231, 6143, 3061, 751, 191, 73],699007,6),
    (1882653399043332138856165146624,1175331700296822177252329822407,[573763, 31231, 6143, 3061, 127, 73, 43],573763,6)]) ?_ ?_
  · intro s member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl
    · exact block22
    · exact block23
    · exact block24
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block39 : TernarySound.Refuted 12 8 88 (105059972107298930688,65590662999893323219,[6143, 3061, 751, 191, 127, 73, 61, 43],6143,6) := by
  refine TernarySound.refuted_of_closed (fr := [(10553064078233962989748224,6588385326350284637378893,[100447, 6143, 3061, 751, 191, 127, 61],100447,6),
    (13770420664047885443137536,8597033790059017767637549,[131071, 6143, 3061, 751, 191, 127, 73, 61, 43],131071,6),
    (7792088011254147091267584,4864662702713088103183573,[74167, 6143, 3061, 751, 191, 61, 43],74167,6),
    (9625804764414942627495936,6009482134713226166647999,[91621, 6143, 3061, 191, 127, 73, 43],91621,6),
    (3281233048855160203247616,2048461996149668377452589,[31231, 6143, 3061, 751, 191, 127, 73, 43],31231,6)]) ?_ ?_
  · intro s member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · exact block34
    · exact block35
    · exact block36
    · exact block37
    · exact block38
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block40 : TernarySound.Refuted 12 8 88 (9451304569490927935694649843700975630195822697516592267264,5900402920181494501474558019023280365561472220951033010163,[2147477503, 6152191, 388111, 31231, 6277, 3061],2147477503,5) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block41 : TernarySound.Refuted 12 8 88 (3498235475994225992897381723054693714992595597021725851648,2183931186421809972898354455152187753772981571903603681267,[794851327, 6152191, 1048573, 31231, 6277, 3061],794851327,5) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block42 : TernarySound.Refuted 12 8 88 (4401119244269823995182884972238095971316783906816,2747597081663814059277974200516353612092518494221,[6152191, 1048573, 388111, 31231, 6277, 3061],6152191,5) := by
  refine TernarySound.refuted_of_closed (fr := [(9451304569490927935694649843700975630195822697516592267264,5900402920181494501474558019023280365561472220951033010163,[2147477503, 6152191, 388111, 31231, 6277, 3061],2147477503,5),
    (3498235475994225992897381723054693714992595597021725851648,2183931186421809972898354455152187753772981571903603681267,[794851327, 6152191, 1048573, 31231, 6277, 3061],794851327,5)]) ?_ ?_
  · intro s member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · exact block40
    · exact block41
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block43 : TernarySound.Refuted 12 8 88 (715374169770680758205024318525510252494848,446604645672381442526406316142712996409331,[1048573, 388111, 31231, 6277, 3061, 751],1048573,5) := by
  refine TernarySound.refuted_of_closed (fr := [(4401119244269823995182884972238095971316783906816,2747597081663814059277974200516353612092518494221,[6152191, 1048573, 388111, 31231, 6277, 3061],6152191,5)]) ?_ ?_
  · intro s member
    obtain rfl := List.mem_singleton.mp member
    exact block42
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block44 : TernarySound.Refuted 12 8 88 (2118264114150216806807799493691465244082176,1322422910458102010962981239941710998931289,[3104887, 524287, 31231, 6277, 3061, 751],3104887,5) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block45 : TernarySound.Refuted 12 8 88 (682235273591258946154514911227543552,425916598722627268226824757210716847,[524287, 388111, 31231, 6277, 3061, 751],524287,5) := by
  refine TernarySound.refuted_of_closed (fr := [(715374169770680758205024318525510252494848,446604645672381442526406316142712996409331,[1048573, 388111, 31231, 6277, 3061, 751],1048573,5),
    (2118264114150216806807799493691465244082176,1322422910458102010962981239941710998931289,[3104887, 524287, 31231, 6277, 3061, 751],3104887,5)]) ?_ ?_
  · intro s member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · exact block43
    · exact block44
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block46 : TernarySound.Refuted 12 8 88 (1843215797941523988449273195689672704,1150713702194427477001183465922669021,[1048573, 31231, 6277, 3061, 751, 191, 127],1048573,5) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block47 : TernarySound.Refuted 12 8 88 (1757830918887483371177688170496,1097409243032604765716057409377,[524287, 31231, 6277, 3061, 751, 191, 127],524287,5) := by
  refine TernarySound.refuted_of_closed (fr := [(1843215797941523988449273195689672704,1150713702194427477001183465922669021,[1048573, 31231, 6277, 3061, 751, 191, 127],1048573,5)]) ?_ ?_
  · intro s member
    obtain rfl := List.mem_singleton.mp member
    exact block46
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block48 : TernarySound.Refuted 12 8 88 (1301260516340749637898473570304,812372991744268441191226860881,[388111, 31231, 6277, 3061, 751],388111,5) := by
  refine TernarySound.refuted_of_closed (fr := [(682235273591258946154514911227543552,425916598722627268226824757210716847,[524287, 388111, 31231, 6277, 3061, 751],524287,5)]) ?_ ?_
  · intro s member
    obtain rfl := List.mem_singleton.mp member
    exact block45
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block49 : TernarySound.Refuted 12 8 88 (6980849854046791960680212260549714976111956328448,4358112000344116801879365719282517506387279749567,[6152191, 4194271, 524287, 36671, 6277, 3061, 127, 61],6152191,6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block50 : TernarySound.Refuted 12 8 88 (6779873010972198743811220006148590057291323015168,4232643074314195109274426559201284738950229276127,[5975071, 4194271, 524287, 36671, 6277, 751, 127],5975071,6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block51 : TernarySound.Refuted 12 8 88 (1134693106789708767327192041560100038508544,708383728714553368365735998651946518953537,[4194271, 524287, 36671, 6277, 3061, 751, 127, 61],4194271,6) := by
  refine TernarySound.refuted_of_closed (fr := [(6980849854046791960680212260549714976111956328448,4358112000344116801879365719282517506387279749567,[6152191, 4194271, 524287, 36671, 6277, 3061, 127, 61],6152191,6),
    (6779873010972198743811220006148590057291323015168,4232643074314195109274426559201284738950229276127,[5975071, 4194271, 524287, 36671, 6277, 751, 127],5975071,6)]) ?_ ?_
  · intro s member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · exact block49
    · exact block50
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block52 : TernarySound.Refuted 12 8 88 (270533982247624562099737938207178752,168893170878694621393261426992186847,[524287, 131071, 36671, 6277, 3061, 751, 127, 61],524287,6) := by
  refine TernarySound.refuted_of_closed (fr := [(1134693106789708767327192041560100038508544,708383728714553368365735998651946518953537,[4194271, 524287, 36671, 6277, 3061, 751, 127, 61],4194271,6)]) ?_ ?_
  · intro s member
    obtain rfl := List.mem_singleton.mp member
    exact block51
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block53 : TernarySound.Refuted 12 8 88 (577463748806775566001858674688,360509049596291115821472187813,[146683, 6277, 3061, 751, 127, 61],146683,6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block54 : TernarySound.Refuted 12 8 88 (740867472863531700412867411968,462526127742596159526783609703,[91621, 75323, 3061, 191, 127],91621,6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block55 : TernarySound.Refuted 12 8 88 (14070752104311950652997632,8784564724108815648292511,[131071, 6277, 3061, 751, 191, 127, 61],131071,5) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block56 : TernarySound.Refuted 12 8 88 (9835742563638836232978432,6140569649942197728805061,[91621, 6277, 3061, 191, 127],91621,5) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block57 : TernarySound.Refuted 12 8 88 (3352796399855581991534592,2093146011693222921255071,[31231, 6277, 3061, 751, 191, 127],31231,5) := by
  refine TernarySound.refuted_of_closed (fr := [(1757830918887483371177688170496,1097409243032604765716057409377,[524287, 31231, 6277, 3061, 751, 191, 127],524287,5),
    (1301260516340749637898473570304,812372991744268441191226860881,[388111, 31231, 6277, 3061, 751],388111,5)]) ?_ ?_
  · intro s member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · exact block47
    · exact block48
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block58 : TernarySound.Refuted 12 8 88 (5235309132561380076945408,3268433657335448823311647,[48767, 6277, 3061, 751, 191, 61],48767,6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block59 : TernarySound.Refuted 12 8 88 (3936787576059935412191232,2457742544100482781382111,[36671, 6277, 3061, 751, 127, 61],36671,6) := by
  refine TernarySound.refuted_of_closed (fr := [(577463748806775566001858674688,360509049596291115821472187813,[146683, 6277, 3061, 751, 127, 61],146683,6),
    (270533982247624562099737938207178752,168893170878694621393261426992186847,[524287, 131071, 36671, 6277, 3061, 751, 127, 61],524287,6)]) ?_ ?_
  · intro s member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · exact block53
    · exact block52
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block60 : TernarySound.Refuted 12 8 88 (107351319155212025856,67021421398393356641,[6277, 3061, 751, 191, 127, 61],6277,5) := by
  refine TernarySound.refuted_of_closed (fr := [(14070752104311950652997632,8784564724108815648292511,[131071, 6277, 3061, 751, 191, 127, 61],131071,5),
    (9835742563638836232978432,6140569649942197728805061,[91621, 6277, 3061, 191, 127],91621,5),
    (3352796399855581991534592,2093146011693222921255071,[31231, 6277, 3061, 751, 191, 127],31231,5),
    (5235309132561380076945408,3268433657335448823311647,[48767, 6277, 3061, 751, 191, 61],48767,6),
    (3936787576059935412191232,2457742544100482781382111,[36671, 6277, 3061, 751, 127, 61],36671,6),
    (740867472863531700412867411968,462526127742596159526783609703,[91621, 75323, 3061, 191, 127],91621,6)]) ?_ ?_
  · intro s member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    · exact block55
    · exact block56
    · exact block57
    · exact block58
    · exact block59
    · exact block54
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block61 : TernarySound.Refuted 12 8 88 (312954164500658614705147871232,195378436085636087978364156589,[131071, 15493, 9011, 3061, 191, 73, 43],131071,6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block62 : TernarySound.Refuted 12 8 88 (423843435386718753773901053952,264611484178977734076680765359,[131071, 20983, 9011, 3061, 191, 127, 73],131071,6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block63 : TernarySound.Refuted 12 8 88 (120861604621994019630838972416,75454369345412235257170111183,[31231, 25111, 9011, 3061, 191, 127],31231,6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block64 : TernarySound.Refuted 12 8 88 (2387650791173237722054656,1490630544404453219845459,[15493, 9011, 3061, 191, 73, 43],15493,6) := by
  refine TernarySound.refuted_of_closed (fr := [(312954164500658614705147871232,195378436085636087978364156589,[131071, 15493, 9011, 3061, 191, 73, 43],131071,6)]) ?_ ?_
  · intro s member
    obtain rfl := List.mem_singleton.mp member
    exact block61
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block65 : TernarySound.Refuted 12 8 88 (3869800352907083108057088,2416008752374635306495793,[25111, 9011, 3061, 191, 127, 61],25111,6) := by
  refine TernarySound.refuted_of_closed (fr := [(120861604621994019630838972416,75454369345412235257170111183,[31231, 25111, 9011, 3061, 191, 127],31231,6)]) ?_ ?_
  · intro s member
    obtain rfl := List.mem_singleton.mp member
    exact block63
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block66 : TernarySound.Refuted 12 8 88 (3233668788045644788924416,2018840812834095521333329,[20983, 9011, 3061, 191, 127, 73],20983,6) := by
  refine TernarySound.refuted_of_closed (fr := [(423843435386718753773901053952,264611484178977734076680765359,[131071, 20983, 9011, 3061, 191, 127, 73],131071,6)]) ?_ ?_
  · intro s member
    obtain rfl := List.mem_singleton.mp member
    exact block62
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block67 : TernarySound.Refuted 12 8 88 (154101638774573236224,96213163648386575863,[9011, 3061, 191, 127, 73, 61, 43],9011,6) := by
  refine TernarySound.refuted_of_closed (fr := [(2387650791173237722054656,1490630544404453219845459,[15493, 9011, 3061, 191, 73, 43],15493,6),
    (3869800352907083108057088,2416008752374635306495793,[25111, 9011, 3061, 191, 127, 61],25111,6),
    (3233668788045644788924416,2018840812834095521333329,[20983, 9011, 3061, 191, 127, 73],20983,6)]) ?_ ?_
  · intro s member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl
    · exact block64
    · exact block65
    · exact block66
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block68 : TernarySound.Refuted 12 8 88 (26277174123748784718634173563362481014900260864,16404714466030142256786409104530429819147542219,[2338603, 524287, 131071, 66047, 15493, 9343, 751],2338603,6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block69 : TernarySound.Refuted 12 8 88 (163509174828157022563158982656,102079015072218694094042382049,[66047, 15493, 9343, 3061, 751, 191],66047,6) := by
  refine TernarySound.refuted_of_closed (fr := [(26277174123748784718634173563362481014900260864,16404714466030142256786409104530429819147542219,[2338603, 524287, 131071, 66047, 15493, 9343, 751],2338603,6)]) ?_ ?_
  · intro s member
    obtain rfl := List.mem_singleton.mp member
    exact block68
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block70 : TernarySound.Refuted 12 8 88 (324483323689986029272625577984,202576931344811671288631263457,[131071, 15493, 9343, 3061, 751, 191, 43],131071,5) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block71 : TernarySound.Refuted 12 8 88 (230127874783124704812047794176,143669795813106320452100742019,[92957, 9343, 3061, 751, 191, 43],92957,6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block72 : TernarySound.Refuted 12 8 88 (9914961664313320400804621174683891168909983744,6189863504720716954791245797165315848025072201,[4194271, 146683, 20983, 9343, 3061, 751, 127],4194271,6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block73 : TernarySound.Refuted 12 8 88 (163832838356586295010909599778699225134061749575946585767936,102280040951188228074320085410892029420727011354161692645073,[16777183, 6152191, 167863, 146683, 9343, 3061, 127],16777183,6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block74 : TernarySound.Refuted 12 8 88 (18035347802733214477370050127855616,11259470614160375542982836931083561,[146683, 20983, 9343, 3061, 751, 127],146683,6) := by
  refine TernarySound.refuted_of_closed (fr := [(163832838356586295010909599778699225134061749575946585767936,102280040951188228074320085410892029420727011354161692645073,[16777183, 6152191, 167863, 146683, 9343, 3061, 127],16777183,6)]) ?_ ?_
  · intro s member
    obtain rfl := List.mem_singleton.mp member
    exact block73
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block75 : TernarySound.Refuted 12 8 88 (439457729721870842794422042624,274360791996913657693755231467,[131071, 20983, 9343, 3061, 751, 191, 127],131071,5) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block76 : TernarySound.Refuted 12 8 88 (122953749575503902793556557824,76760569487673251453698362667,[36671, 20983, 9343, 3061, 751, 127],36671,6) := by
  refine TernarySound.refuted_of_closed (fr := [(18035347802733214477370050127855616,11259470614160375542982836931083561,[146683, 20983, 9343, 3061, 751, 127],146683,6),
    (9914961664313320400804621174683891168909983744,6189863504720716954791245797165315848025072201,[4194271, 146683, 20983, 9343, 3061, 751, 127],4194271,6)]) ?_ ?_
  · intro s member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · exact block74
    · exact block72
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block77 : TernarySound.Refuted 12 8 88 (183000929600749994855526039552,114250076045823920132986396819,[36671, 31231, 9343, 3061, 751, 127, 43],36671,6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block78 : TernarySound.Refuted 12 8 88 (3352796399855581991534592,2093222696072461930509077,[20983, 9343, 3061, 751, 191, 127],20983,5) := by
  refine TernarySound.refuted_of_closed (fr := [(439457729721870842794422042624,274360791996913657693755231467,[131071, 20983, 9343, 3061, 751, 191, 127],131071,5),
    (122953749575503902793556557824,76760569487673251453698362667,[36671, 20983, 9343, 3061, 751, 127],36671,6)]) ?_ ?_
  · intro s member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · exact block75
    · exact block76
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block79 : TernarySound.Refuted 12 8 88 (4990208595133889475772416,3115542964353955990646189,[31231, 9343, 3061, 751, 191, 127, 43],31231,5) := by
  refine TernarySound.refuted_of_closed (fr := [(183000929600749994855526039552,114250076045823920132986396819,[36671, 31231, 9343, 3061, 751, 127, 43],36671,6)]) ?_ ?_
  · intro s member
    obtain rfl := List.mem_singleton.mp member
    exact block77
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block80 : TernarySound.Refuted 12 8 88 (2475611295242202982121472,1545551123778804398292767,[15493, 9343, 3061, 751, 191, 43],15493,5) := by
  refine TernarySound.refuted_of_closed (fr := [(163509174828157022563158982656,102079015072218694094042382049,[66047, 15493, 9343, 3061, 751, 191],66047,6),
    (324483323689986029272625577984,202576931344811671288631263457,[131071, 15493, 9343, 3061, 751, 191, 43],131071,5),
    (230127874783124704812047794176,143669795813106320452100742019,[92957, 9343, 3061, 751, 191, 43],92957,6)]) ?_ ?_
  · intro s member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl
    · exact block69
    · exact block70
    · exact block71
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block81 : TernarySound.Refuted 12 8 88 (2514597299891686493650944,1569892082547411399724603,[15737, 9343, 3061, 751, 191, 127],15737,6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block82 : TernarySound.Refuted 12 8 88 (159778707579850457088,99758027740192628819,[9343, 3061, 751, 191, 127, 61, 43],9343,5) := by
  refine TernarySound.refuted_of_closed (fr := [(3352796399855581991534592,2093222696072461930509077,[20983, 9343, 3061, 751, 191, 127],20983,5),
    (4990208595133889475772416,3115542964353955990646189,[31231, 9343, 3061, 751, 191, 127, 43],31231,5),
    (2475611295242202982121472,1545551123778804398292767,[15493, 9343, 3061, 751, 191, 43],15493,5),
    (2514597299891686493650944,1569892082547411399724603,[15737, 9343, 3061, 751, 191, 127],15737,6)]) ?_ ?_
  · intro s member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact block78
    · exact block79
    · exact block80
    · exact block81
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block83 : TernarySound.Refuted 12 8 88 (264941277316160421888,165423431850455356769,[15493, 3061, 751, 191, 73, 43],15493,5) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block84 : TernarySound.Refuted 12 8 88 (269113580895942475776,168028693411903178821,[15737, 3061, 751, 191, 127, 73],15737,6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block85 : TernarySound.Refuted 12 8 88 (317060872853765750784,197967846765590445353,[18541, 3061, 751, 191, 61, 43],18541,5) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block86 : TernarySound.Refuted 12 8 88 (358818107861256634368,224041816983031352939,[20983, 3061, 751, 191, 127, 73],20983,5) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block87 : TernarySound.Refuted 12 8 88 (429405276620848103424,268117717498017457163,[25111, 3061, 751, 191, 127, 61],25111,5) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block88 : TernarySound.Refuted 12 8 88 (456867241986134900736,285265463677055171161,[26717, 3061, 751, 191, 127, 43],26717,6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block89 : TernarySound.Refuted 12 8 88 (479336122739551371264,299295437823540573523,[28031, 3061, 751, 191, 127, 61, 43],28031,6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block90 : TernarySound.Refuted 12 8 88 (534054858212102897664,333462802563839879123,[31231, 3061, 751, 191, 127, 73, 43],31231,5) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block91 : TernarySound.Refuted 12 8 88 (564697350076731752448,352596526818407490259,[33023, 3061, 751, 191, 127, 73, 61],33023,6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block92 : TernarySound.Refuted 12 8 88 (627076708515440492544,391547322622348698643,[36671, 3061, 751, 127, 73, 61, 43],36671,6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block93 : TernarySound.Refuted 12 8 88 (833913528601685262336,520699961340680073811,[48767, 3061, 751, 191, 73, 61, 43],48767,6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block94 : TernarySound.Refuted 12 8 88 (842634327067623161856,526145385096165275641,[49277, 3061, 751, 127, 73, 61],49277,6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block95 : TernarySound.Refuted 12 8 88 (1129394700153463504896,705203730938296324051,[66047, 3061, 751, 191, 127, 73, 61],66047,6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block96 : TernarySound.Refuted 12 8 88 (1268243491415063003136,791903418966805812011,[74167, 3061, 751, 191, 61, 43],74167,5) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block97 : TernarySound.Refuted 12 8 88 (1566699994208161234944,978265039022175836993,[91621, 3061, 191, 127, 73, 43],91621,5) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block98 : TernarySound.Refuted 12 8 88 (1717621106483392413696,1072502901896513859251,[100447, 3061, 751, 191, 127, 61],100447,5) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block99 : TernarySound.Refuted 12 8 88 (1827468967944539602944,1141093886612664715243,[106871, 3061, 751, 191, 127, 43],106871,6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block100 : TernarySound.Refuted 12 8 88 (2241142608117029142528,1399399164049327465579,[131063, 3061, 751, 191, 73, 61],131063,6) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem block101 : TernarySound.Refuted 12 8 88 (2241279404955710521344,1399484582461178213843,[131071, 3061, 751, 191, 127, 73, 61, 43],131071,5) := by
  refine TernarySound.refuted_of_closed (fr := []) ?_ ?_
  · simp
  · decide +kernel

theorem checked : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p prime high residue far T allowed balance W listed fixed
  have normalized :
      (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-12)*3^8*(∏ r ∈ T,r) := by
    simpa only [show 3*4=12 by decide, show (9:ℕ)^4=3^8 by decide] using balance
  have profile := BalanceProfile.extract prime high residue (by omega : 12 ≤ p) far allowed normalized
  have steps := BalanceProfile.steps (bits := 88) (by decide : 2 ≤ 8) profile
  have gap := BalanceProfile.search_gap (bits := 88) profile
    (BalanceProfile.gap (by decide : 1 ≤ 8) profile)
  simp only [mem_insert, mem_singleton] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine block39 T steps gap ⟨by decide, ?_, by decide, ?_, ?_⟩
    · change (105059972107298930688:ℚ) / 65590662999893323219 = ∏ q ∈ T.filter (· ≤ 6143), (1 + 1/(q:ℚ))
      rw [fixed]
      decide +kernel
    · intro q
      change q ∈ ([6143, 3061, 751, 191, 127, 73, 61, 43] : List ℕ) ↔
        q ∈ (T.filter (· ≤ 6143)).filter (fun r ↦ ∀ s ∈ T.filter (· ≤ 6143), ¬ r ∣ s+1)
      have tops : ([6143, 3061, 751, 191, 127, 73, 61, 43] : List ℕ).toFinset =
          (T.filter (· ≤ 6143)).filter (fun r ↦ ∀ s ∈ T.filter (· ≤ 6143), ¬ r ∣ s+1) := by
        rw [fixed]
        decide +kernel
      rw [← tops]
      exact List.mem_toFinset.symm
    · change 6 ≤ ∑ q ∈ T.filter (· ≤ 6143), (q+1).factorization 3
      rw [fixed]
      decide +kernel
  · refine block60 T steps gap ⟨by decide, ?_, by decide, ?_, ?_⟩
    · change (107351319155212025856:ℚ) / 67021421398393356641 = ∏ q ∈ T.filter (· ≤ 6277), (1 + 1/(q:ℚ))
      rw [fixed]
      decide +kernel
    · intro q
      change q ∈ ([6277, 3061, 751, 191, 127, 61] : List ℕ) ↔
        q ∈ (T.filter (· ≤ 6277)).filter (fun r ↦ ∀ s ∈ T.filter (· ≤ 6277), ¬ r ∣ s+1)
      have tops : ([6277, 3061, 751, 191, 127, 61] : List ℕ).toFinset =
          (T.filter (· ≤ 6277)).filter (fun r ↦ ∀ s ∈ T.filter (· ≤ 6277), ¬ r ∣ s+1) := by
        rw [fixed]
        decide +kernel
      rw [← tops]
      exact List.mem_toFinset.symm
    · change 5 ≤ ∑ q ∈ T.filter (· ≤ 6277), (q+1).factorization 3
      rw [fixed]
      decide +kernel
  · refine block67 T steps gap ⟨by decide, ?_, by decide, ?_, ?_⟩
    · change (154101638774573236224:ℚ) / 96213163648386575863 = ∏ q ∈ T.filter (· ≤ 9011), (1 + 1/(q:ℚ))
      rw [fixed]
      decide +kernel
    · intro q
      change q ∈ ([9011, 3061, 191, 127, 73, 61, 43] : List ℕ) ↔
        q ∈ (T.filter (· ≤ 9011)).filter (fun r ↦ ∀ s ∈ T.filter (· ≤ 9011), ¬ r ∣ s+1)
      have tops : ([9011, 3061, 191, 127, 73, 61, 43] : List ℕ).toFinset =
          (T.filter (· ≤ 9011)).filter (fun r ↦ ∀ s ∈ T.filter (· ≤ 9011), ¬ r ∣ s+1) := by
        rw [fixed]
        decide +kernel
      rw [← tops]
      exact List.mem_toFinset.symm
    · change 6 ≤ ∑ q ∈ T.filter (· ≤ 9011), (q+1).factorization 3
      rw [fixed]
      decide +kernel
  · refine block82 T steps gap ⟨by decide, ?_, by decide, ?_, ?_⟩
    · change (159778707579850457088:ℚ) / 99758027740192628819 = ∏ q ∈ T.filter (· ≤ 9343), (1 + 1/(q:ℚ))
      rw [fixed]
      decide +kernel
    · intro q
      change q ∈ ([9343, 3061, 751, 191, 127, 61, 43] : List ℕ) ↔
        q ∈ (T.filter (· ≤ 9343)).filter (fun r ↦ ∀ s ∈ T.filter (· ≤ 9343), ¬ r ∣ s+1)
      have tops : ([9343, 3061, 751, 191, 127, 61, 43] : List ℕ).toFinset =
          (T.filter (· ≤ 9343)).filter (fun r ↦ ∀ s ∈ T.filter (· ≤ 9343), ¬ r ∣ s+1) := by
        rw [fixed]
        decide +kernel
      rw [← tops]
      exact List.mem_toFinset.symm
    · change 5 ≤ ∑ q ∈ T.filter (· ≤ 9343), (q+1).factorization 3
      rw [fixed]
      decide +kernel
  · refine block83 T steps gap ⟨by decide, ?_, by decide, ?_, ?_⟩
    · change (264941277316160421888:ℚ) / 165423431850455356769 = ∏ q ∈ T.filter (· ≤ 15493), (1 + 1/(q:ℚ))
      rw [fixed]
      decide +kernel
    · intro q
      change q ∈ ([15493, 3061, 751, 191, 73, 43] : List ℕ) ↔
        q ∈ (T.filter (· ≤ 15493)).filter (fun r ↦ ∀ s ∈ T.filter (· ≤ 15493), ¬ r ∣ s+1)
      have tops : ([15493, 3061, 751, 191, 73, 43] : List ℕ).toFinset =
          (T.filter (· ≤ 15493)).filter (fun r ↦ ∀ s ∈ T.filter (· ≤ 15493), ¬ r ∣ s+1) := by
        rw [fixed]
        decide +kernel
      rw [← tops]
      exact List.mem_toFinset.symm
    · change 5 ≤ ∑ q ∈ T.filter (· ≤ 15493), (q+1).factorization 3
      rw [fixed]
      decide +kernel
  · refine block84 T steps gap ⟨by decide, ?_, by decide, ?_, ?_⟩
    · change (269113580895942475776:ℚ) / 168028693411903178821 = ∏ q ∈ T.filter (· ≤ 15737), (1 + 1/(q:ℚ))
      rw [fixed]
      decide +kernel
    · intro q
      change q ∈ ([15737, 3061, 751, 191, 127, 73] : List ℕ) ↔
        q ∈ (T.filter (· ≤ 15737)).filter (fun r ↦ ∀ s ∈ T.filter (· ≤ 15737), ¬ r ∣ s+1)
      have tops : ([15737, 3061, 751, 191, 127, 73] : List ℕ).toFinset =
          (T.filter (· ≤ 15737)).filter (fun r ↦ ∀ s ∈ T.filter (· ≤ 15737), ¬ r ∣ s+1) := by
        rw [fixed]
        decide +kernel
      rw [← tops]
      exact List.mem_toFinset.symm
    · change 6 ≤ ∑ q ∈ T.filter (· ≤ 15737), (q+1).factorization 3
      rw [fixed]
      decide +kernel
  · refine block85 T steps gap ⟨by decide, ?_, by decide, ?_, ?_⟩
    · change (317060872853765750784:ℚ) / 197967846765590445353 = ∏ q ∈ T.filter (· ≤ 18541), (1 + 1/(q:ℚ))
      rw [fixed]
      decide +kernel
    · intro q
      change q ∈ ([18541, 3061, 751, 191, 61, 43] : List ℕ) ↔
        q ∈ (T.filter (· ≤ 18541)).filter (fun r ↦ ∀ s ∈ T.filter (· ≤ 18541), ¬ r ∣ s+1)
      have tops : ([18541, 3061, 751, 191, 61, 43] : List ℕ).toFinset =
          (T.filter (· ≤ 18541)).filter (fun r ↦ ∀ s ∈ T.filter (· ≤ 18541), ¬ r ∣ s+1) := by
        rw [fixed]
        decide +kernel
      rw [← tops]
      exact List.mem_toFinset.symm
    · change 5 ≤ ∑ q ∈ T.filter (· ≤ 18541), (q+1).factorization 3
      rw [fixed]
      decide +kernel
  · refine block86 T steps gap ⟨by decide, ?_, by decide, ?_, ?_⟩
    · change (358818107861256634368:ℚ) / 224041816983031352939 = ∏ q ∈ T.filter (· ≤ 20983), (1 + 1/(q:ℚ))
      rw [fixed]
      decide +kernel
    · intro q
      change q ∈ ([20983, 3061, 751, 191, 127, 73] : List ℕ) ↔
        q ∈ (T.filter (· ≤ 20983)).filter (fun r ↦ ∀ s ∈ T.filter (· ≤ 20983), ¬ r ∣ s+1)
      have tops : ([20983, 3061, 751, 191, 127, 73] : List ℕ).toFinset =
          (T.filter (· ≤ 20983)).filter (fun r ↦ ∀ s ∈ T.filter (· ≤ 20983), ¬ r ∣ s+1) := by
        rw [fixed]
        decide +kernel
      rw [← tops]
      exact List.mem_toFinset.symm
    · change 5 ≤ ∑ q ∈ T.filter (· ≤ 20983), (q+1).factorization 3
      rw [fixed]
      decide +kernel
  · refine block87 T steps gap ⟨by decide, ?_, by decide, ?_, ?_⟩
    · change (429405276620848103424:ℚ) / 268117717498017457163 = ∏ q ∈ T.filter (· ≤ 25111), (1 + 1/(q:ℚ))
      rw [fixed]
      decide +kernel
    · intro q
      change q ∈ ([25111, 3061, 751, 191, 127, 61] : List ℕ) ↔
        q ∈ (T.filter (· ≤ 25111)).filter (fun r ↦ ∀ s ∈ T.filter (· ≤ 25111), ¬ r ∣ s+1)
      have tops : ([25111, 3061, 751, 191, 127, 61] : List ℕ).toFinset =
          (T.filter (· ≤ 25111)).filter (fun r ↦ ∀ s ∈ T.filter (· ≤ 25111), ¬ r ∣ s+1) := by
        rw [fixed]
        decide +kernel
      rw [← tops]
      exact List.mem_toFinset.symm
    · change 5 ≤ ∑ q ∈ T.filter (· ≤ 25111), (q+1).factorization 3
      rw [fixed]
      decide +kernel
  · refine block88 T steps gap ⟨by decide, ?_, by decide, ?_, ?_⟩
    · change (456867241986134900736:ℚ) / 285265463677055171161 = ∏ q ∈ T.filter (· ≤ 26717), (1 + 1/(q:ℚ))
      rw [fixed]
      decide +kernel
    · intro q
      change q ∈ ([26717, 3061, 751, 191, 127, 43] : List ℕ) ↔
        q ∈ (T.filter (· ≤ 26717)).filter (fun r ↦ ∀ s ∈ T.filter (· ≤ 26717), ¬ r ∣ s+1)
      have tops : ([26717, 3061, 751, 191, 127, 43] : List ℕ).toFinset =
          (T.filter (· ≤ 26717)).filter (fun r ↦ ∀ s ∈ T.filter (· ≤ 26717), ¬ r ∣ s+1) := by
        rw [fixed]
        decide +kernel
      rw [← tops]
      exact List.mem_toFinset.symm
    · change 6 ≤ ∑ q ∈ T.filter (· ≤ 26717), (q+1).factorization 3
      rw [fixed]
      decide +kernel
  · refine block89 T steps gap ⟨by decide, ?_, by decide, ?_, ?_⟩
    · change (479336122739551371264:ℚ) / 299295437823540573523 = ∏ q ∈ T.filter (· ≤ 28031), (1 + 1/(q:ℚ))
      rw [fixed]
      decide +kernel
    · intro q
      change q ∈ ([28031, 3061, 751, 191, 127, 61, 43] : List ℕ) ↔
        q ∈ (T.filter (· ≤ 28031)).filter (fun r ↦ ∀ s ∈ T.filter (· ≤ 28031), ¬ r ∣ s+1)
      have tops : ([28031, 3061, 751, 191, 127, 61, 43] : List ℕ).toFinset =
          (T.filter (· ≤ 28031)).filter (fun r ↦ ∀ s ∈ T.filter (· ≤ 28031), ¬ r ∣ s+1) := by
        rw [fixed]
        decide +kernel
      rw [← tops]
      exact List.mem_toFinset.symm
    · change 6 ≤ ∑ q ∈ T.filter (· ≤ 28031), (q+1).factorization 3
      rw [fixed]
      decide +kernel
  · refine block90 T steps gap ⟨by decide, ?_, by decide, ?_, ?_⟩
    · change (534054858212102897664:ℚ) / 333462802563839879123 = ∏ q ∈ T.filter (· ≤ 31231), (1 + 1/(q:ℚ))
      rw [fixed]
      decide +kernel
    · intro q
      change q ∈ ([31231, 3061, 751, 191, 127, 73, 43] : List ℕ) ↔
        q ∈ (T.filter (· ≤ 31231)).filter (fun r ↦ ∀ s ∈ T.filter (· ≤ 31231), ¬ r ∣ s+1)
      have tops : ([31231, 3061, 751, 191, 127, 73, 43] : List ℕ).toFinset =
          (T.filter (· ≤ 31231)).filter (fun r ↦ ∀ s ∈ T.filter (· ≤ 31231), ¬ r ∣ s+1) := by
        rw [fixed]
        decide +kernel
      rw [← tops]
      exact List.mem_toFinset.symm
    · change 5 ≤ ∑ q ∈ T.filter (· ≤ 31231), (q+1).factorization 3
      rw [fixed]
      decide +kernel
  · refine block91 T steps gap ⟨by decide, ?_, by decide, ?_, ?_⟩
    · change (564697350076731752448:ℚ) / 352596526818407490259 = ∏ q ∈ T.filter (· ≤ 33023), (1 + 1/(q:ℚ))
      rw [fixed]
      decide +kernel
    · intro q
      change q ∈ ([33023, 3061, 751, 191, 127, 73, 61] : List ℕ) ↔
        q ∈ (T.filter (· ≤ 33023)).filter (fun r ↦ ∀ s ∈ T.filter (· ≤ 33023), ¬ r ∣ s+1)
      have tops : ([33023, 3061, 751, 191, 127, 73, 61] : List ℕ).toFinset =
          (T.filter (· ≤ 33023)).filter (fun r ↦ ∀ s ∈ T.filter (· ≤ 33023), ¬ r ∣ s+1) := by
        rw [fixed]
        decide +kernel
      rw [← tops]
      exact List.mem_toFinset.symm
    · change 6 ≤ ∑ q ∈ T.filter (· ≤ 33023), (q+1).factorization 3
      rw [fixed]
      decide +kernel
  · refine block92 T steps gap ⟨by decide, ?_, by decide, ?_, ?_⟩
    · change (627076708515440492544:ℚ) / 391547322622348698643 = ∏ q ∈ T.filter (· ≤ 36671), (1 + 1/(q:ℚ))
      rw [fixed]
      decide +kernel
    · intro q
      change q ∈ ([36671, 3061, 751, 127, 73, 61, 43] : List ℕ) ↔
        q ∈ (T.filter (· ≤ 36671)).filter (fun r ↦ ∀ s ∈ T.filter (· ≤ 36671), ¬ r ∣ s+1)
      have tops : ([36671, 3061, 751, 127, 73, 61, 43] : List ℕ).toFinset =
          (T.filter (· ≤ 36671)).filter (fun r ↦ ∀ s ∈ T.filter (· ≤ 36671), ¬ r ∣ s+1) := by
        rw [fixed]
        decide +kernel
      rw [← tops]
      exact List.mem_toFinset.symm
    · change 6 ≤ ∑ q ∈ T.filter (· ≤ 36671), (q+1).factorization 3
      rw [fixed]
      decide +kernel
  · refine block93 T steps gap ⟨by decide, ?_, by decide, ?_, ?_⟩
    · change (833913528601685262336:ℚ) / 520699961340680073811 = ∏ q ∈ T.filter (· ≤ 48767), (1 + 1/(q:ℚ))
      rw [fixed]
      decide +kernel
    · intro q
      change q ∈ ([48767, 3061, 751, 191, 73, 61, 43] : List ℕ) ↔
        q ∈ (T.filter (· ≤ 48767)).filter (fun r ↦ ∀ s ∈ T.filter (· ≤ 48767), ¬ r ∣ s+1)
      have tops : ([48767, 3061, 751, 191, 73, 61, 43] : List ℕ).toFinset =
          (T.filter (· ≤ 48767)).filter (fun r ↦ ∀ s ∈ T.filter (· ≤ 48767), ¬ r ∣ s+1) := by
        rw [fixed]
        decide +kernel
      rw [← tops]
      exact List.mem_toFinset.symm
    · change 6 ≤ ∑ q ∈ T.filter (· ≤ 48767), (q+1).factorization 3
      rw [fixed]
      decide +kernel
  · refine block94 T steps gap ⟨by decide, ?_, by decide, ?_, ?_⟩
    · change (842634327067623161856:ℚ) / 526145385096165275641 = ∏ q ∈ T.filter (· ≤ 49277), (1 + 1/(q:ℚ))
      rw [fixed]
      decide +kernel
    · intro q
      change q ∈ ([49277, 3061, 751, 127, 73, 61] : List ℕ) ↔
        q ∈ (T.filter (· ≤ 49277)).filter (fun r ↦ ∀ s ∈ T.filter (· ≤ 49277), ¬ r ∣ s+1)
      have tops : ([49277, 3061, 751, 127, 73, 61] : List ℕ).toFinset =
          (T.filter (· ≤ 49277)).filter (fun r ↦ ∀ s ∈ T.filter (· ≤ 49277), ¬ r ∣ s+1) := by
        rw [fixed]
        decide +kernel
      rw [← tops]
      exact List.mem_toFinset.symm
    · change 6 ≤ ∑ q ∈ T.filter (· ≤ 49277), (q+1).factorization 3
      rw [fixed]
      decide +kernel
  · refine block95 T steps gap ⟨by decide, ?_, by decide, ?_, ?_⟩
    · change (1129394700153463504896:ℚ) / 705203730938296324051 = ∏ q ∈ T.filter (· ≤ 66047), (1 + 1/(q:ℚ))
      rw [fixed]
      decide +kernel
    · intro q
      change q ∈ ([66047, 3061, 751, 191, 127, 73, 61] : List ℕ) ↔
        q ∈ (T.filter (· ≤ 66047)).filter (fun r ↦ ∀ s ∈ T.filter (· ≤ 66047), ¬ r ∣ s+1)
      have tops : ([66047, 3061, 751, 191, 127, 73, 61] : List ℕ).toFinset =
          (T.filter (· ≤ 66047)).filter (fun r ↦ ∀ s ∈ T.filter (· ≤ 66047), ¬ r ∣ s+1) := by
        rw [fixed]
        decide +kernel
      rw [← tops]
      exact List.mem_toFinset.symm
    · change 6 ≤ ∑ q ∈ T.filter (· ≤ 66047), (q+1).factorization 3
      rw [fixed]
      decide +kernel
  · refine block96 T steps gap ⟨by decide, ?_, by decide, ?_, ?_⟩
    · change (1268243491415063003136:ℚ) / 791903418966805812011 = ∏ q ∈ T.filter (· ≤ 74167), (1 + 1/(q:ℚ))
      rw [fixed]
      decide +kernel
    · intro q
      change q ∈ ([74167, 3061, 751, 191, 61, 43] : List ℕ) ↔
        q ∈ (T.filter (· ≤ 74167)).filter (fun r ↦ ∀ s ∈ T.filter (· ≤ 74167), ¬ r ∣ s+1)
      have tops : ([74167, 3061, 751, 191, 61, 43] : List ℕ).toFinset =
          (T.filter (· ≤ 74167)).filter (fun r ↦ ∀ s ∈ T.filter (· ≤ 74167), ¬ r ∣ s+1) := by
        rw [fixed]
        decide +kernel
      rw [← tops]
      exact List.mem_toFinset.symm
    · change 5 ≤ ∑ q ∈ T.filter (· ≤ 74167), (q+1).factorization 3
      rw [fixed]
      decide +kernel
  · refine block97 T steps gap ⟨by decide, ?_, by decide, ?_, ?_⟩
    · change (1566699994208161234944:ℚ) / 978265039022175836993 = ∏ q ∈ T.filter (· ≤ 91621), (1 + 1/(q:ℚ))
      rw [fixed]
      decide +kernel
    · intro q
      change q ∈ ([91621, 3061, 191, 127, 73, 43] : List ℕ) ↔
        q ∈ (T.filter (· ≤ 91621)).filter (fun r ↦ ∀ s ∈ T.filter (· ≤ 91621), ¬ r ∣ s+1)
      have tops : ([91621, 3061, 191, 127, 73, 43] : List ℕ).toFinset =
          (T.filter (· ≤ 91621)).filter (fun r ↦ ∀ s ∈ T.filter (· ≤ 91621), ¬ r ∣ s+1) := by
        rw [fixed]
        decide +kernel
      rw [← tops]
      exact List.mem_toFinset.symm
    · change 5 ≤ ∑ q ∈ T.filter (· ≤ 91621), (q+1).factorization 3
      rw [fixed]
      decide +kernel
  · refine block98 T steps gap ⟨by decide, ?_, by decide, ?_, ?_⟩
    · change (1717621106483392413696:ℚ) / 1072502901896513859251 = ∏ q ∈ T.filter (· ≤ 100447), (1 + 1/(q:ℚ))
      rw [fixed]
      decide +kernel
    · intro q
      change q ∈ ([100447, 3061, 751, 191, 127, 61] : List ℕ) ↔
        q ∈ (T.filter (· ≤ 100447)).filter (fun r ↦ ∀ s ∈ T.filter (· ≤ 100447), ¬ r ∣ s+1)
      have tops : ([100447, 3061, 751, 191, 127, 61] : List ℕ).toFinset =
          (T.filter (· ≤ 100447)).filter (fun r ↦ ∀ s ∈ T.filter (· ≤ 100447), ¬ r ∣ s+1) := by
        rw [fixed]
        decide +kernel
      rw [← tops]
      exact List.mem_toFinset.symm
    · change 5 ≤ ∑ q ∈ T.filter (· ≤ 100447), (q+1).factorization 3
      rw [fixed]
      decide +kernel
  · refine block99 T steps gap ⟨by decide, ?_, by decide, ?_, ?_⟩
    · change (1827468967944539602944:ℚ) / 1141093886612664715243 = ∏ q ∈ T.filter (· ≤ 106871), (1 + 1/(q:ℚ))
      rw [fixed]
      decide +kernel
    · intro q
      change q ∈ ([106871, 3061, 751, 191, 127, 43] : List ℕ) ↔
        q ∈ (T.filter (· ≤ 106871)).filter (fun r ↦ ∀ s ∈ T.filter (· ≤ 106871), ¬ r ∣ s+1)
      have tops : ([106871, 3061, 751, 191, 127, 43] : List ℕ).toFinset =
          (T.filter (· ≤ 106871)).filter (fun r ↦ ∀ s ∈ T.filter (· ≤ 106871), ¬ r ∣ s+1) := by
        rw [fixed]
        decide +kernel
      rw [← tops]
      exact List.mem_toFinset.symm
    · change 6 ≤ ∑ q ∈ T.filter (· ≤ 106871), (q+1).factorization 3
      rw [fixed]
      decide +kernel
  · refine block100 T steps gap ⟨by decide, ?_, by decide, ?_, ?_⟩
    · change (2241142608117029142528:ℚ) / 1399399164049327465579 = ∏ q ∈ T.filter (· ≤ 131063), (1 + 1/(q:ℚ))
      rw [fixed]
      decide +kernel
    · intro q
      change q ∈ ([131063, 3061, 751, 191, 73, 61] : List ℕ) ↔
        q ∈ (T.filter (· ≤ 131063)).filter (fun r ↦ ∀ s ∈ T.filter (· ≤ 131063), ¬ r ∣ s+1)
      have tops : ([131063, 3061, 751, 191, 73, 61] : List ℕ).toFinset =
          (T.filter (· ≤ 131063)).filter (fun r ↦ ∀ s ∈ T.filter (· ≤ 131063), ¬ r ∣ s+1) := by
        rw [fixed]
        decide +kernel
      rw [← tops]
      exact List.mem_toFinset.symm
    · change 6 ≤ ∑ q ∈ T.filter (· ≤ 131063), (q+1).factorization 3
      rw [fixed]
      decide +kernel
  · refine block101 T steps gap ⟨by decide, ?_, by decide, ?_, ?_⟩
    · change (2241279404955710521344:ℚ) / 1399484582461178213843 = ∏ q ∈ T.filter (· ≤ 131071), (1 + 1/(q:ℚ))
      rw [fixed]
      decide +kernel
    · intro q
      change q ∈ ([131071, 3061, 751, 191, 127, 73, 61, 43] : List ℕ) ↔
        q ∈ (T.filter (· ≤ 131071)).filter (fun r ↦ ∀ s ∈ T.filter (· ≤ 131071), ¬ r ∣ s+1)
      have tops : ([131071, 3061, 751, 191, 127, 73, 61, 43] : List ℕ).toFinset =
          (T.filter (· ≤ 131071)).filter (fun r ↦ ∀ s ∈ T.filter (· ≤ 131071), ¬ r ∣ s+1) := by
        rw [fixed]
        decide +kernel
      rw [← tops]
      exact List.mem_toFinset.symm
    · change 5 ≤ ∑ q ∈ T.filter (· ≤ 131071), (q+1).factorization 3
      rw [fixed]
      decide +kernel

end H4Block1041Light

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := H4Block1041Light.checked
