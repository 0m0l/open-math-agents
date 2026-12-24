import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib

open private WindowCover.Covers WindowCover.Closed WindowCover.add WindowCover.empty WindowCover.node
  from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1

namespace WindowCover

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c0 : WindowCover.Covers (567754598776639584568541024596784711866338087272448,354446833617293353731343408981531015470651280462769,[1015423, 783487, 524287, 131071, 9343, 6143, 1471, 127, 43],1015423,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1 : WindowCover.Covers (486874235537818984951892691274103404628017152,303953801148259216941093903124528868405974253,[682237, 524287, 131071, 9343, 6143, 6121, 1471, 127],682237,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2 : WindowCover.Covers (561231533280875676778025957193934797986070528,350374857697290888999279457619751439029807439,[786431, 524287, 131071, 9343, 7933, 6143, 6121, 1471, 127, 43],786431,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3 : WindowCover.Covers (640086207939846368180797914802604103708966912,399603614290202223968099841034382926098650863,[896927, 524287, 131071, 7933, 6143, 6121, 1471, 127, 43],896927,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c4 : WindowCover.Covers (573410561279445704828631465343999509572616192,357978191392760633085743118416106971884543193,[803497, 524287, 131071, 7933, 6143, 6121, 1471, 127],803497,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c5 : WindowCover.Covers (559130568882200523691129050127616357173297152,349063231399420097566574136080757492661335503,[783487, 524287, 131071, 9343, 7933, 6143, 1471, 127, 43],783487,5) :=
  WindowCover.node (WindowCover.add c0 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c6 : WindowCover.Covers (498842025268043956849739543007174142545887232,311425259373562604280247518005279031653010383,[699007, 524287, 131071, 9343, 7933, 6143, 6121, 1471],699007,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7 : WindowCover.Covers (65729795495393095634366202339133489152,41034935243081900791905183622690941433,[131071, 36857, 12241, 7933, 1471, 127, 73, 43],131071,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c8 : WindowCover.Covers (11083191610937882525284236670320613835931648,6919214877378735086112479907355667368834769,[131071, 97927, 63463, 6143, 1471, 127, 73, 43],131071,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c9 : WindowCover.Covers (113176942354973884132058621337315311616,70656865597626140759060115262957788647,[131071, 63463, 12241, 6143, 1471, 127, 73, 43],131071,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c10 : WindowCover.Covers (863471545066634247833699198435328,539073216788047247362575361925657,[63463, 12241, 6143, 1471, 127, 73, 43],63463,5) :=
  WindowCover.node (WindowCover.add c9 (WindowCover.add c8 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c11 : WindowCover.Covers (960670598355995697892377300566016,599756434737621165002117116737073,[70607, 12241, 7933, 6143, 127, 73, 43],70607,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c12 : WindowCover.Covers (449314324723946322331716915560448,280506985771105750589387929610497,[33023, 12241, 7933, 6143, 1471, 127, 73],33023,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c13 : WindowCover.Covers (10384869506568466649384484864,6483307311170191182193579697,[9343, 7933, 6143, 6121, 1471, 127, 43],9343,5) :=
  WindowCover.node (WindowCover.add c1 (WindowCover.add c2 (WindowCover.add c3 (WindowCover.add c4 (WindowCover.add c5 (WindowCover.add c6 WindowCover.empty)))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c14 : WindowCover.Covers (13605690550022599392312164352,8494291426312138527371466239,[12241, 7933, 6143, 1471, 127, 73, 43],12241,5) :=
  WindowCover.node (WindowCover.add c10 (WindowCover.add c11 (WindowCover.add c12 (WindowCover.add c7 WindowCover.empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c15 : WindowCover.Covers (1684441224859068355276084905446858058551132386492416,1051588492805250314721998300099827706120946897450779,[12050431, 783487, 131071, 126943, 9343, 8191, 6143, 127, 43],12050431,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c16 : WindowCover.Covers (8774583514926263558708492133260849984475031016118700474368,5477930386814992454506666286304354493889473535488192284293,[11184127, 4194271, 1048447, 126943, 9343, 6143, 6121, 1471],11184127,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c17 : WindowCover.Covers (784556785734771951707678250218599964563623647379456,489795080726013970916698843486340462146886702510459,[4194271, 1048447, 126943, 9343, 6143, 6121, 1471, 127, 43],4194271,5) :=
  WindowCover.node (WindowCover.add c16 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c18 : WindowCover.Covers (392233125716817816513597658142791157581977288179712,244869221900257187367585305769370388964511758607697,[2096893, 131071, 126943, 9343, 6143, 6121, 1471, 127, 43],2096893,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c19 : WindowCover.Covers (187054341190741075377962671524069007580725248,116777165978548827893261747628214882192134629,[1048447, 131071, 126943, 9343, 6143, 6121, 1471, 127, 43],1048447,5) :=
  WindowCover.node (WindowCover.add c17 (WindowCover.add c18 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c20 : WindowCover.Covers (139782642220550130922782262531904089293324288,87265633304339928980299401747524856672839909,[783487, 131071, 126943, 9343, 8191, 6143, 1471, 127, 43],783487,5) :=
  WindowCover.node (WindowCover.add c15 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c21 : WindowCover.Covers (124710506317010989212434885751793535636471808,77856159118360280051528798713101949985528549,[699007, 131071, 126943, 9343, 8191, 6143, 6121, 1471],699007,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c22 : WindowCover.Covers (160021551984961592045199478700651025927241728,99900703754831540894122048625187434023793989,[896927, 131071, 126943, 8191, 6143, 6121, 1471, 127, 43],896927,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c23 : WindowCover.Covers (140307883320218919194506489298483699496517632,87593539222942250079332316701754745845276517,[786431, 131071, 126943, 9343, 8191, 6143, 6121, 1471, 127, 43],786431,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c24 : WindowCover.Covers (76827266968157033079135901901918409043229138279441891328,47962894361584712982203542221911487460360242190423552463,[783487, 524287, 524221, 126943, 9343, 6143, 1471, 127, 43],783487,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c25 : WindowCover.Covers (102821070180868491673033727639609277798887730816844038144,64190721772550108994645877823443648893692327038405226477,[1048573, 524221, 126943, 9343, 6143, 6121, 1471, 127, 43],1048573,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c26 : WindowCover.Covers (187030793853173576386997885878926283439603712,116762799478006644170726127048019333001045327,[524221, 126943, 9343, 6143, 6121, 1471, 127, 43],524221,5) :=
  WindowCover.node (WindowCover.add c24 (WindowCover.add c25 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c27 : WindowCover.Covers (178410699615756885775892244082748030976,111381086481766677660636873040043876507,[131071, 126943, 9343, 8191, 6143, 6121, 1471, 127, 43],131071,5) :=
  WindowCover.node (WindowCover.add c19 (WindowCover.add c20 (WindowCover.add c21 (WindowCover.add c22 (WindowCover.add c23 WindowCover.empty))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c28 : WindowCover.Covers (356777841931802893405843108223093047296,222735829884736865121248723435381896187,[262111, 126943, 9343, 6143, 6121, 1471, 127, 43],262111,5) :=
  WindowCover.node (WindowCover.add c26 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c29 : WindowCover.Covers (143738653343425683792910101464340245715615744,89735542336054276974031102580319616571135173,[524287, 195071, 131071, 9343, 8191, 6143, 6121, 3967, 1471, 43],524287,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c30 : WindowCover.Covers (151888847801845648260902007253805471243965386719232,94823593753131442063344081339214507618987421267017,[1048573, 196583, 131071, 9343, 6143, 6121, 3967, 1471, 127, 43],1048573,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c31 : WindowCover.Covers (4009334942689041738787033038822800190199782538680358341070945523859456,2503008395430333410641848704954134869745553000068399691769729860559311,[12050431, 4194271, 783487, 524287, 524221, 9343, 6143, 3967, 127, 43],12050431,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c32 : WindowCover.Covers (2011884127124161440466624101323252022967949642137817727738266970488832,1256009427035148789636143234009410353570575604978130543348858462077773,[12050431, 1572607, 1048573, 524221, 131071, 9343, 6121, 3967, 127, 43],12050431,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c33 : WindowCover.Covers (1351734647911545967813513068076559952931591165811346285824148120797184,843881299588962341917948516978256779917066669927378655829858759555789,[8096383, 1572607, 1048573, 524221, 131071, 9343, 6121, 3967, 127],8096383,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c34 : WindowCover.Covers (935086598845781402226679059900644338153675979211978039724100656157432041852650066597352833024,583769961169652577553985184127013323209727075482783118531935280967342609755397427425492715947,[306151423, 100646911, 33554167, 2031103, 1048573, 524221, 6121, 1471, 127, 43],306151423,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c35 : WindowCover.Covers (30346953173681274042941680217552721078407517746292997185472322192745638658048,18945453748955133702235580586113904193628513510710159727485171659881193245099,[33554167, 2031103, 1048573, 524221, 9343, 6143, 6121, 1471, 127, 43],33554167,5) :=
  WindowCover.node (WindowCover.add c34 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c36 : WindowCover.Covers (2598451679082385946388115842405775931992139420596035463434056673263616,1622200915600256015696445094690673128994247655643079218766987854499917,[12050431, 2031103, 1048573, 524221, 131071, 9343, 6143, 6121, 127, 43],12050431,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c37 : WindowCover.Covers (904416797748681297743448152776511135022257674405546195795178774593536,564622979582688901269269494489727734669393327830494487539660026722797,[4194271, 2031103, 1048573, 524221, 9343, 6143, 6121, 1471, 127, 43],4194271,5) :=
  WindowCover.node (WindowCover.add c35 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c38 : WindowCover.Covers (215631412971948719049086027986861876154493002458006108281765888,134617667666845776362392772066880689080270046411043656344489907,[2031103, 1048573, 524221, 131071, 9343, 6143, 6121, 1471, 127, 43],2031103,5) :=
  WindowCover.node (WindowCover.add c36 (WindowCover.add c37 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c39 : WindowCover.Covers (166955352897237330617410570950755294330356757511914736976920576,104229419431981212094085533870897261149462256161470950155132083,[1572607, 1048573, 524221, 131071, 9343, 6121, 3967, 1471, 127, 43],1572607,5) :=
  WindowCover.node (WindowCover.add c32 (WindowCover.add c33 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c40 : WindowCover.Covers (165057766227396391205010534485740617989615265236809965788725248,103044764497259929418267809015031544129389543546920632267018377,[1554733, 1048573, 524221, 131071, 9343, 6143, 3967, 1471, 43],1554733,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c41 : WindowCover.Covers (250433029345855995926115856426132941495535136267872105465380864,156344162287026722507321537287403737357991640724040781009745459,[2358911, 1048573, 524221, 131071, 9343, 6121, 3967, 1471, 127, 43],2358911,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c42 : WindowCover.Covers (79325557222478247414202332793107588465103743481873956864,49522577273794300712055020620027575942878908676658070511,[783487, 524287, 524221, 131071, 9343, 6143, 3967, 1471, 127, 43],783487,5) :=
  WindowCover.node (WindowCover.add c31 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c43 : WindowCover.Covers (159221335735234070859482088007861433079932134033377460224,99401204715342863199877866272445753561709348001017525871,[1572607, 524287, 524221, 131071, 9343, 6121, 3967, 1471, 127, 43],1572607,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c44 : WindowCover.Covers (106164634096505505896835429395472548995272030608972316672,66278109808732386472962115691267596512963668711554094669,[1048573, 524221, 131071, 9343, 6143, 6121, 3967, 1471, 127, 43],1048573,5) :=
  WindowCover.node (WindowCover.add c38 (WindowCover.add c39 (WindowCover.add c40 (WindowCover.add c41 WindowCover.empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c45 : WindowCover.Covers (81351503248482206288822223179673921127744046724645126144,50787367590989894202755212151739974227237177496204442041,[803497, 524287, 524221, 131071, 6143, 6121, 3967, 1471, 127],803497,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c46 : WindowCover.Covers (70772237868314606948040996468413746219234037437430759424,44182772876158931491947465367700569093174433420522265071,[699007, 524287, 524221, 131071, 9343, 6143, 6121, 3967, 1471],699007,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c47 : WindowCover.Covers (90810980370398741903801551456380191026318935878673629184,56692882800164521880722173411504560519470713518704066831,[896927, 524287, 524221, 131071, 6143, 6121, 3967, 1471, 127, 43],896927,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c48 : WindowCover.Covers (101246677961217335063462787934349458402813755260928,63207911903827760654682235467885971232297292331153,[524287, 524221, 131071, 9343, 6143, 6121, 3967, 1471, 127, 43],524287,5) :=
  WindowCover.node (WindowCover.add c42 (WindowCover.add c43 (WindowCover.add c44 (WindowCover.add c45 (WindowCover.add c46 (WindowCover.add c47 WindowCover.empty)))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c49 : WindowCover.Covers (158670786115429924352850122479026054738655937213170188288,99057529972500741634809878155595016966417533650520263343,[1048573, 783487, 262111, 131071, 9343, 6143, 3967, 1471, 127, 43],1048573,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c50 : WindowCover.Covers (135723631187632280783190461192884699815781425490937511936,84731700306650250094447520186447077869292819102303977157,[896927, 783487, 524287, 262111, 131071, 6143, 3967, 1471, 127, 43],896927,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c51 : WindowCover.Covers (135004326160127974308672654845492455904624448110592,84282722127039800946447138454393412498115171693851,[699007, 524287, 262111, 131071, 9343, 6143, 6121, 3967, 1471],699007,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c52 : WindowCover.Covers (151320542103304034195822252391367757295771149402112,94468892459085577861350500304313592822261810718491,[783487, 524287, 262111, 131071, 9343, 6143, 3967, 1471, 127, 43],783487,5) :=
  WindowCover.node (WindowCover.add c49 (WindowCover.add c50 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c53 : WindowCover.Covers (151889137507384412040374435336148260223038382931968,94823865061565960996263799277871417288103284502683,[786431, 524287, 262111, 131071, 9343, 6143, 6121, 3967, 1471, 127, 43],786431,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c54 : WindowCover.Covers (102050514262773901839626573741474612337353913532416,63709744774589769692558984899933411934346278027419,[528383, 524287, 262111, 131071, 9343, 6143, 6121, 3967, 1471, 127],528383,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c55 : WindowCover.Covers (193137025842519648285388228525986048664141824,120574932907738836587397749170456679973326693,[524287, 262111, 131071, 9343, 6143, 6121, 3967, 1471, 127, 43],524287,5) :=
  WindowCover.node (WindowCover.add c51 (WindowCover.add c52 (WindowCover.add c53 (WindowCover.add c54 WindowCover.empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c56 : WindowCover.Covers (276284731639651749065477698124865601536,172483934709634550897339580857794012867,[196583, 131071, 9343, 6143, 6121, 3967, 1471, 127, 43],196583,6) :=
  WindowCover.node (WindowCover.add c30 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c57 : WindowCover.Covers (368379642186202332087303597499820802048,229978872082921828287555764629786128539,[262111, 131071, 9343, 6143, 6121, 3967, 1471, 127, 43],262111,5) :=
  WindowCover.node (WindowCover.add c55 (WindowCover.add c48 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c58 : WindowCover.Covers (1361165615964942060668123200094208,849776735370651613710407893737317,[126943, 9343, 8191, 6143, 6121, 1471, 127, 43],126943,5) :=
  WindowCover.node (WindowCover.add c27 (WindowCover.add c28 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c59 : WindowCover.Covers (360588710722308931153191118446092353536,225113875013830590413652310735025276171,[1048447, 24481, 6143, 3967, 1471, 127, 73, 43],1048447,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c60 : WindowCover.Covers (361914296212261051233404630441033465856,225941465747511598262074708021335160361,[1048447, 24571, 12241, 3967, 1471, 127, 73, 43],1048447,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c61 : WindowCover.Covers (154255016770964533605271844589806813184,96301042259817552246317262381221611573,[391711, 28031, 8191, 6143, 3967, 1471, 127, 43],391711,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c62 : WindowCover.Covers (24973057107728332525200701643688517583603738083328,15590570765476667242124566370298944891942415898933,[1048447, 391711, 131071, 33023, 6143, 3967, 1471, 127, 73],1048447,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c63 : WindowCover.Covers (59903131379868595283438244818401980047380575526322509364238275157764471783424,37397231093743908550916188124330473911362113703052189620827527598400238288703,[67108351, 12050431, 2113471, 1048573, 1048447, 12241, 6143, 3967, 127, 73],67108351,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c64 : WindowCover.Covers (74074773996250922581439767419902376474177305959690626574319616,46244522593491442285887273402466250038934432851837316181664063,[2113471, 1048573, 1048447, 131071, 12241, 6143, 3967, 1471, 127, 73],2113471,6) :=
  WindowCover.node (WindowCover.add c63 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c65 : WindowCover.Covers (52564826138361412377589811042534665278142229054358552576,32815992293944708687377945359692094118714949777921430827,[1572607, 1048447, 524287, 131071, 33023, 12241, 3967, 1471, 127, 73],1572607,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c66 : WindowCover.Covers (67890172648829471887318502492506924030079838078671781888,42383545536938332112892418101856783952255261892377149483,[2031103, 1048447, 524287, 131071, 33023, 12241, 6143, 1471, 127, 73],2031103,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c67 : WindowCover.Covers (52372296659586688011889701853464662027489746528927481856,32695796901444788795097612787554346758997106660905655467,[1566847, 1048447, 524287, 131071, 33023, 6143, 3967, 1471, 127, 73],1566847,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c68 : WindowCover.Covers (33425256731722980156268956435764453238278216220672,20867255642347203520891071551692249951014430037461,[1048447, 524287, 131071, 33023, 12241, 6143, 3967, 1471, 127, 73],1048447,6) :=
  WindowCover.node (WindowCover.add c65 (WindowCover.add c66 (WindowCover.add c67 (WindowCover.add c64 WindowCover.empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c69 : WindowCover.Covers (31880700551408348488688953992724916484440064,19903014308159786351519029146625675833889963,[524287, 131071, 33023, 12241, 8191, 6143, 3967, 1471, 127, 73],524287,6) :=
  WindowCover.node (WindowCover.add c68 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c70 : WindowCover.Covers (60807610609833428361299427018594582528,37962059536398549556862995166055377749,[131071, 33023, 12241, 8191, 6143, 3967, 1471, 127, 73],131071,6) :=
  WindowCover.node (WindowCover.add c69 (WindowCover.add c62 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c71 : WindowCover.Covers (58892527170217092360662799556339040256,36766467973304858255425373998554736117,[126943, 33023, 12241, 8191, 6143, 1471, 127, 73],126943,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c72 : WindowCover.Covers (9779483884448770855290409979552290115243372307434962944,6105289068545198926814678201467755472146951380867058151,[1048573, 262111, 131071, 36857, 12241, 3967, 1471, 127, 73, 43],1048573,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c73 : WindowCover.Covers (9326460397119107335572320102875228753758315872256,5822474037139234871405880374058606765715836075187,[524287, 262111, 131071, 36857, 12241, 3967, 1471, 127, 73, 43],524287,6) :=
  WindowCover.node (WindowCover.add c72 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c74 : WindowCover.Covers (9694066893347145573076751113084214652953314415280817107369984,6051961631086910515361507052244127919768649151032843969845097,[1179421, 524287, 391711, 131071, 8191, 3967, 1471, 127, 73, 43],1179421,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c75 : WindowCover.Covers (24005787546827386808366596778489044915043563781643677357143001923584,14986700937703013120976546323490594580684199427765806510228377854517,[2096893, 783421, 524287, 131071, 36857, 3967, 1471, 127, 73, 43],2096893,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c76 : WindowCover.Covers (10919244373431207227882261483590352391253490203342405632,6816842967298700191766922266549974380883272202062301927,[783421, 524287, 131071, 36857, 8191, 3967, 1471, 127, 73, 43],783421,6) :=
  WindowCover.node (WindowCover.add c75 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c77 : WindowCover.Covers (13937883252488706250120958415247915416280740397056,8701378910316037215962965336070866597759406758387,[524287, 391711, 131071, 36857, 8191, 3967, 1471, 127, 73, 43],524287,6) :=
  WindowCover.node (WindowCover.add c76 (WindowCover.add c74 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c78 : WindowCover.Covers (21999702454823612100300096130027027595345295878639321088,13734347246779061016128926260601317653125562442190976989,[1048447, 589711, 524287, 131071, 12241, 3967, 1471, 127, 73, 43],1048447,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c79 : WindowCover.Covers (26584402565934574604265133696075278122483712,16596594823667260900924427529331962451404301,[391711, 131071, 36857, 8191, 3967, 1471, 127, 73, 43],391711,6) :=
  WindowCover.node (WindowCover.add c77 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c80 : WindowCover.Covers (35581966476617275575220974632505298321932288,22213772169574092164792322237748918457126317,[524287, 131071, 36857, 12241, 8191, 3967, 1471, 127, 73, 43],524287,6) :=
  WindowCover.node (WindowCover.add c78 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c81 : WindowCover.Covers (65729795495393095634366202339133489152,41035087971780188375381189154974772403,[126943, 36857, 12241, 8191, 1471, 127, 73, 43],126943,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c82 : WindowCover.Covers (67867215111956168318216275467882725376,42369488790632024377473258420958212691,[131071, 36857, 12241, 8191, 3967, 1471, 127, 73, 43],131071,6) :=
  WindowCover.node (WindowCover.add c79 (WindowCover.add c80 (WindowCover.add c73 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c83 : WindowCover.Covers (77411042237075004487965439205553733632,48327743609691385131000637469070318163,[149503, 36857, 12241, 8191, 3967, 1471, 127, 43],149503,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c84 : WindowCover.Covers (8793668568122913168788336589683373782335488,5489865840052105123175944248092299754864467,[131071, 97927, 48767, 8191, 6143, 3967, 1471, 73, 43],131071,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c85 : WindowCover.Covers (4465213850847180357194666400163064805699184754688,2787621506912868034140847085526356814739561150933,[391711, 131071, 126943, 48767, 8191, 6143, 1471, 73, 43],391711,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c86 : WindowCover.Covers (89797285435451690719593339899552464896,56060798758790784187976188876329304021,[131071, 48767, 12241, 8191, 6143, 3967, 1471, 73, 43],131071,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c87 : WindowCover.Covers (86969197100204310811676459809942536192,54295198608671472081347219022727154293,[126943, 48767, 12241, 8191, 6143, 1471, 73, 43],126943,6) :=
  WindowCover.node (WindowCover.add c85 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c88 : WindowCover.Covers (117785054340434184721325599112678080512,73534049306025072621993146488282247413,[126943, 66047, 12241, 8191, 6143, 1471, 127, 73],126943,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c89 : WindowCover.Covers (3337151799188624377232034167684030647300245159936,2083380994911115395507206552381060331523475318077,[262111, 131071, 97927, 70607, 6143, 3967, 127, 73, 43],262111,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c90 : WindowCover.Covers (12731778015461422511109884964000239009660928,7948468377561855074785898159104579096350307,[131071, 97927, 70607, 8191, 6143, 3967, 127, 73, 43],131071,6) :=
  WindowCover.node (WindowCover.add c89 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c91 : WindowCover.Covers (966527110945305737668807280980077632565206791080640512,603400177203753528963520144328142901621283367422222779,[391711, 149503, 131071, 126943, 70607, 8191, 6143, 127, 43],391711,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c92 : WindowCover.Covers (382585178274879770230869866677080787001653088220023183039118235750299586265088,238846101285613507158701798950476944339715854545894938642201431020204252037593,[1048573, 783421, 524221, 131071, 126943, 70607, 6143, 127, 73, 43],1048573,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c93 : WindowCover.Covers (1694525591984802931773373381529926345963529286331662336,1057890636623031251748508247660541019824727294558679323,[391711, 262111, 131071, 126943, 70607, 6143, 127, 73, 43],391711,6) :=
  WindowCover.node (WindowCover.add c92 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c94 : WindowCover.Covers (4661246844394536450568102232484411485493796012032,2910019982509157931426163850628087621654502995001,[282427, 131071, 126943, 12241, 8191, 6143, 127, 73, 43],282427,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c95 : WindowCover.Covers (16504195208671011551857826534495204036050944,10303618218191454540203889325836721070062363,[131071, 126943, 70607, 12241, 8191, 6143, 127, 73, 43],131071,6) :=
  WindowCover.node (WindowCover.add c94 (WindowCover.add c93 (WindowCover.add c91 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c96 : WindowCover.Covers (99635370637752426723044073052028534784,62203003921509621003590834095785192037,[100447, 70607, 12241, 8191, 6143, 3967, 127],100447,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c97 : WindowCover.Covers (97135757564250354851607398712160026624,60642463836865935827039529408523465117,[97927, 70607, 8191, 6143, 3967, 127, 73, 43],97927,6) :=
  WindowCover.node (WindowCover.add c90 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c98 : WindowCover.Covers (73567977156945105778061612079114092544,45928800181654047019555799500055754157,[74167, 70607, 12241, 8191, 6143, 3967, 43],74167,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c99 : WindowCover.Covers (11245617928372727017287885636971882530374173158823625027985757700096,7020585173027027161181982201082870702517044405120217038829159424779,[12050431, 1048447, 524287, 131071, 126943, 97927, 74167, 6143, 43],12050431,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c100 : WindowCover.Covers (933324996160145775542675945306998763893278959512894637604864,582670353545617330757155117869628620158609974189628256520031,[1048573, 131071, 126943, 97927, 74167, 8191, 6143, 1471, 43],1048573,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c101 : WindowCover.Covers (890089775409409136162708540653305120948334556753166336,555679340919151390277219724205781209470976245039332747,[524287, 131071, 126943, 97927, 74167, 8191, 6143, 1471, 43],524287,5) :=
  WindowCover.node (WindowCover.add c100 (WindowCover.add c99 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c102 : WindowCover.Covers (933095367340357036906689273812778688495838445103033752748032,582529791756700142137233810487594064380473325184260246968023,[524221, 391711, 131071, 126943, 74167, 6143, 1471, 43],524221,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c103 : WindowCover.Covers (132265653923227389359424615960954273792,82574527758716695098268894811216700893,[126943, 74167, 12241, 8191, 6143, 1471, 43],126943,5) :=
  WindowCover.node (WindowCover.add c102 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c104 : WindowCover.Covers (896988847241445648906095676241538169991118153834299392,559989139046166362996866007054697459255886535121558419,[262111, 149503, 131071, 126943, 97927, 6143, 1471, 127, 43],262111,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c105 : WindowCover.Covers (138186785857322394688056027445035270144,86271241732713083065682433901708846157,[100447, 97927, 8191, 6143, 3967, 1471, 127],100447,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c106 : WindowCover.Covers (927850503690085271626272995278848,579268248789023992043619155749291,[66047, 12241, 8191, 6143, 3967, 1471, 127, 73],66047,6) :=
  WindowCover.node (WindowCover.add c88 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c107 : WindowCover.Covers (343926175377614274769174168338432,214711735561101887280570511179893,[24481, 8191, 6143, 3967, 1471, 127, 73, 43],24481,5) :=
  WindowCover.node (WindowCover.add c59 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c108 : WindowCover.Covers (517785759826325747056703761809408,323256012318758721437032283426221,[36857, 12241, 8191, 3967, 1471, 127, 73, 43],36857,6) :=
  WindowCover.node (WindowCover.add c81 (WindowCover.add c82 (WindowCover.add c83 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c109 : WindowCover.Covers (991909949802409472792331087249408,619261938350668720853692336214971,[70607, 12241, 8191, 6143, 3967, 127, 73, 43],70607,6) :=
  WindowCover.node (WindowCover.add c96 (WindowCover.add c97 (WindowCover.add c98 (WindowCover.add c95 WindowCover.empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c110 : WindowCover.Covers (685098918422330404049631804653568,427713214660686072342289208721451,[48767, 12241, 8191, 6143, 3967, 1471, 73, 43],48767,6) :=
  WindowCover.node (WindowCover.add c86 (WindowCover.add c87 (WindowCover.add c84 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c111 : WindowCover.Covers (1041921271767294156158815036243968,650485081955812412644012626227651,[74167, 12241, 8191, 6143, 3967, 1471, 43],74167,5) :=
  WindowCover.node (WindowCover.add c103 (WindowCover.add c101 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c112 : WindowCover.Covers (463925251845042635813136497639424,289629739121533745503299701429419,[33023, 12241, 8191, 6143, 3967, 1471, 127, 73],33023,6) :=
  WindowCover.node (WindowCover.add c70 (WindowCover.add c71 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c113 : WindowCover.Covers (393797016101024562957662375903232,245847173706680568700693272288043,[28031, 12241, 8191, 6143, 3967, 1471, 127, 43],28031,6) :=
  WindowCover.node (WindowCover.add c61 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c114 : WindowCover.Covers (1375704701510457099076696673353728,858873253882277052233341303390931,[97927, 8191, 6143, 3967, 1471, 127, 73, 43],97927,5) :=
  WindowCover.node (WindowCover.add c105 (WindowCover.add c104 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c115 : WindowCover.Covers (145932501877709748107946735778889201023186190204928,91104967976265225036004649995098923270130787734563,[2031103, 1572607, 131071, 18541, 16381, 6121, 1471, 43],2031103,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c116 : WindowCover.Covers (71848857506907449400890715482264424186642432,44854922658410344052470332619812448344633821,[1572607, 131071, 18541, 16381, 6121, 3967, 1471, 43],1572607,5) :=
  WindowCover.node (WindowCover.add c115 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c117 : WindowCover.Covers (92796489575094205363286169076393609229500416,57932444645270703383620097071359165557657309,[2031103, 131071, 18541, 16381, 6143, 6121, 1471, 43],2031103,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c118 : WindowCover.Covers (35795772163420193535963866959705399678205952,22347127279015001987551768174311188819706461,[783487, 131071, 18541, 16381, 6143, 3967, 1471, 43],783487,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c119 : WindowCover.Covers (19308940543270001835425630385671207431349841287197750877749248,12054477021598642972912286898072654134789226185400632952062011,[4194271, 1572607, 524287, 95203, 16381, 6121, 1471, 127, 73, 43],4194271,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c120 : WindowCover.Covers (2927395314858626850457571207634651911953210933248,1827560156900959670705896082790468871125769587163,[524287, 131071, 95203, 16381, 6143, 6121, 1471, 127, 73, 43],524287,6) :=
  WindowCover.node (WindowCover.add c119 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c121 : WindowCover.Covers (5339475328944922001151161173525202934117951447376883569956992581632,3333408370868458992575445642295355590621921062172669034734929247073,[2031103, 1048573, 786271, 131071, 100447, 16381, 6121, 1471, 127],2031103,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c122 : WindowCover.Covers (2507075066942487558777554799823745067465774519331848192,1565156983456096057122049988623006338095168965525880267,[786271, 524287, 131071, 100447, 16381, 6121, 3967, 1471, 127],786271,5) :=
  WindowCover.node (WindowCover.add c121 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c123 : WindowCover.Covers (6081694631490197488658072373498760315011072,3796789817442990469581775900018544824347371,[131071, 100447, 24571, 16381, 6121, 3967, 1471, 127],131071,5) :=
  WindowCover.node (WindowCover.add c122 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c124 : WindowCover.Covers (3157168503071701230951713608371714770445588400233775104,1971011814276457179456914367241419443039798240439748331,[783487, 524287, 131071, 126943, 24571, 16381, 1471, 127, 73, 43],783487,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c125 : WindowCover.Covers (3021670792902721756379447014034839825582814920704,1886422165340302219776495790366602795969889970557,[393143, 131071, 126943, 24571, 6121, 1471, 127, 73, 43],393143,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c126 : WindowCover.Covers (4029632238236834809150508506029083751691906449408,2515691791027109804574823024812689225270870149013,[524287, 131071, 126943, 24571, 16381, 6121, 1471, 127, 73, 43],524287,5) :=
  WindowCover.node (WindowCover.add c124 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c127 : WindowCover.Covers (1149074817934722426046824691172355913568395198464,717361807242838363555361408309897970473559138197,[149503, 131071, 126943, 24571, 16381, 6121, 1471, 127, 43],149503,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c128 : WindowCover.Covers (58638866732316598196492246730909155328,36608482808890329850437461248029362069,[126943, 24571, 16381, 6121, 1471, 127, 73, 43],126943,5) :=
  WindowCover.node (WindowCover.add c125 (WindowCover.add c126 (WindowCover.add c127 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c129 : WindowCover.Covers (60545701571860041898873769248753188864,37798936926369035108881060659039541493,[131071, 24571, 16381, 6121, 3967, 1471, 127, 73, 43],131071,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c130 : WindowCover.Covers (461927044463043532553663400640512,288385202877593328111337066620683,[24571, 16381, 6121, 3967, 1471, 127, 73, 43],24571,5) :=
  WindowCover.node (WindowCover.add c128 (WindowCover.add c129 (WindowCover.add c123 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c131 : WindowCover.Covers (472078460872372993223489960804352,294723081252665583908012904640103,[25111, 16381, 6143, 6121, 3967, 1471, 127],25111,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c132 : WindowCover.Covers (348569561225531221740600145477632,217612227689286471715123542070493,[18541, 16381, 6143, 6121, 3967, 1471, 43],18541,5) :=
  WindowCover.node (WindowCover.add c116 (WindowCover.add c117 (WindowCover.add c118 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c133 : WindowCover.Covers (36916197000090980623642581522790219776,23046950853855076106406446803624918741,[70607, 24571, 18541, 8191, 6121, 3967, 43],70607,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c134 : WindowCover.Covers (2154443711860700533053957864226696030635108779570037094671825564867604298858496,1345008770668402497374874772589343467259434993380861936006425122350630582841753,[12050431, 4194271, 524287, 524221, 126943, 50221, 24571, 6121, 127],12050431,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c135 : WindowCover.Covers (19470082373226958340981737602089666743790244883676681179523411313038342680750728413184,12155076619184862432992980771678306859294602725373155637676326015648352383132617149429,[24100861, 1048573, 786271, 262111, 131071, 126943, 50221, 6121, 127],24100861,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c136 : WindowCover.Covers (81313134240453691843533736329953166089354398179725716488192,50763508881860932845431606032573912559867718492707701590893,[524287, 262111, 131071, 126943, 50221, 24571, 6121, 1471, 127],524287,5) :=
  WindowCover.node (WindowCover.add c135 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c137 : WindowCover.Covers (155092495423228629767482254657656032732685848578883584,96823893939504379939673510944528307129239745583445139,[262111, 131071, 126943, 50221, 24571, 6121, 1471, 127],262111,5) :=
  WindowCover.node (WindowCover.add c136 (WindowCover.add c134 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c138 : WindowCover.Covers (14048124147439517799574142976,8770545956501037019752890453,[12241, 8191, 6143, 3967, 1471, 127, 73, 43],12241,5) :=
  WindowCover.node (WindowCover.add c106 (WindowCover.add c107 (WindowCover.add c108 (WindowCover.add c109 (WindowCover.add c110 (WindowCover.add c111 (WindowCover.add c112 (WindowCover.add c113 (WindowCover.add c114 (WindowCover.add c60 WindowCover.empty)))))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c139 : WindowCover.Covers (18798919276536038277456592896,11736811805689362586436737073,[16381, 6143, 6121, 3967, 1471, 127, 73, 43],16381,5) :=
  WindowCover.node (WindowCover.add c130 (WindowCover.add c131 (WindowCover.add c132 (WindowCover.add c120 WindowCover.empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c140 : WindowCover.Covers (28197231379748720092397961216,17604859463866267511833042343,[24571, 8191, 6121, 3967, 1471, 127, 73, 43],24571,5) :=
  WindowCover.node (WindowCover.add c137 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c141 : WindowCover.Covers (10722567557071953465056428032,6694159862069209123074197819,[9343, 8191, 6143, 6121, 3967, 1471, 127, 43],9343,5) :=
  WindowCover.node (WindowCover.add c58 (WindowCover.add c56 (WindowCover.add c57 (WindowCover.add c29 WindowCover.empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c142 : WindowCover.Covers (21277594996064657657221349376,13284428770483271577750048353,[18541, 8191, 6143, 6121, 3967, 1471, 43],18541,5) :=
  WindowCover.node (WindowCover.add c133 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c143 : WindowCover.Covers (49798962526889347722339958291647430656,31089516140841388853906467001565822827,[126943, 24481, 9343, 6143, 1471, 127, 43],126943,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c144 : WindowCover.Covers (6845672333432289795707435541370251066099345508346788659812628430848,4273724185631440333345883213251107338866793857573788272699044412879,[1048573, 786271, 783421, 131071, 9343, 3967, 1471, 127, 43],1048573,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c145 : WindowCover.Covers (8303175408963313829535469669813497130849008175458287616,5183648706441919171950372561061148203319632584780261413,[783421, 524287, 131071, 24571, 9343, 3967, 1471, 127, 43],783421,5) :=
  WindowCover.node (WindowCover.add c144 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c146 : WindowCover.Covers (7408505296339173616972627246818436299262088002010087424,4625107996012165355061345142381516479846527491846014071,[699007, 524287, 391711, 131071, 24571, 9343, 3967, 1471],699007,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c147 : WindowCover.Covers (20215222784512749438659945414723909405638656,12620346060741778679849658199109362606704119,[391711, 131071, 24571, 9343, 3967, 1471, 127, 43],391711,5) :=
  WindowCover.node (WindowCover.add c145 (WindowCover.add c146 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c148 : WindowCover.Covers (49982031991288499805299299695382757376,31203811163621329419931203819103542857,[126943, 24571, 12241, 9343, 1471, 127, 43],126943,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c149 : WindowCover.Covers (393732921534601870157701818875904,245809624505654738110263691728599,[24571, 12241, 9343, 3967, 1471, 127, 43],24571,5) :=
  WindowCover.node (WindowCover.add c148 (WindowCover.add c147 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c150 : WindowCover.Covers (1308907172494134944464896,817257949220999770855109,[9343, 6143, 6121, 3967, 1471, 127, 43],9343,5) :=
  WindowCover.node (WindowCover.add c149 (WindowCover.add c143 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c151 : WindowCover.Covers (1111394424932412954771456,693921364783280657411279,[7933, 6143, 6121, 1471, 127, 73, 43],7933,5) :=
  WindowCover.node (WindowCover.add c13 (WindowCover.add c14 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c152 : WindowCover.Covers (1147535055337323786928128,716489335552735644126533,[8191, 6143, 6121, 3967, 1471, 127, 73, 43],8191,5) :=
  WindowCover.node (WindowCover.add c138 (WindowCover.add c139 (WindowCover.add c140 (WindowCover.add c141 (WindowCover.add c142 WindowCover.empty))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c153 : WindowCover.Covers (140079962809731907584,87472754920368165563,[6143, 6121, 3967, 1471, 127, 73, 43],6143,5) :=
  WindowCover.node (WindowCover.add c150 (WindowCover.add c151 (WindowCover.add c152 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem close1 : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro p hp high residue far T allowed balance st mem inv
  have whole : WindowCover.Closed [(140079962809731907584,87472754920368165563,[6143, 6121, 3967, 1471, 127, 73, 43],6143,5)] := (WindowCover.add c153 WindowCover.empty)
  exact whole st mem p hp high residue far T allowed balance inv
end WindowCover

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := WindowCover.close1
