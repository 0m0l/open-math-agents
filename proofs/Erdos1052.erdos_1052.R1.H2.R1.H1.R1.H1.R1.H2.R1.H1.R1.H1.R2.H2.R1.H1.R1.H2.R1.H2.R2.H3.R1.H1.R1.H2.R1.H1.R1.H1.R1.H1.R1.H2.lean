import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

open private WindowCover.Covers WindowCover.Closed WindowCover.add WindowCover.empty WindowCover.node
  from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1

namespace WindowCover

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c0 : WindowCover.Covers (188810766237987047504364076923459414835976994816,117873694560580306342428532595525252351322390743,[1048447, 524287, 131071, 18541, 15823, 12241, 991],1048447,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1 : WindowCover.Covers (180085961571758492080068898909110814113792,112426946293499152882719424630453663705769,[524287, 131071, 18541, 15823, 12241, 8191, 991],524287,4) :=
  WindowCover.node (WindowCover.add c0 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2 : WindowCover.Covers (343486712592617973480356023615094784,214437791311818055535840912764294487,[131071, 18541, 15823, 12241, 8191, 991],131071,4) :=
  WindowCover.node (WindowCover.add c1 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3 : WindowCover.Covers (686889566124544389838280319685361664,428824865290811410262794954532749367,[262111, 18541, 15823, 12241, 991],262111,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c4 : WindowCover.Covers (5991872035964369218625021929030171997243449493590993010688,3740698448816316049960047328926933831205976564240749196203,[1012663, 524287, 196583, 131071, 24481, 991, 127, 73],1012663,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c5 : WindowCover.Covers (6204361181974844980950197690699720373373149728035823419392,3873358281376885577842307591187391696647872735214065353387,[786431, 524287, 262111, 131071, 126583, 24481, 991, 127, 73],786431,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c6 : WindowCover.Covers (7889253211943111395454658115005137600419552775110656,4925236011012899514187904077010432824555330010152277,[524287, 262111, 131071, 126583, 24481, 991, 127, 73],524287,4) :=
  WindowCover.node (WindowCover.add c5 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7 : WindowCover.Covers (11198865019378365695310118286956043546627407872,6991420439744281760034452626999544009704512331,[195071, 131071, 126583, 24481, 8191, 991, 73],195071,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c8 : WindowCover.Covers (15047556327711317816647831182489657593573670912,9394160089822748826859914659357246745685721771,[262111, 131071, 126583, 24481, 991, 127, 73],262111,4) :=
  WindowCover.node (WindowCover.add c6 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c9 : WindowCover.Covers (10923302395870039767768038604698266884554883072,6819386574583532328042176109169636892569819531,[190271, 131071, 126583, 24481, 8191, 127, 73],190271,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c10 : WindowCover.Covers (57408879897567901571266600470370137931776,35840388575156131665057607881230649403061,[131071, 126583, 24481, 8191, 991, 127, 73],131071,4) :=
  WindowCover.node (WindowCover.add c7 (WindowCover.add c8 (WindowCover.add c9 (WindowCover.add c4 WindowCover.empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c11 : WindowCover.Covers (453523983264614023662284336648945664,283137455860235036814245261063734067,[131071, 24481, 15823, 8191, 991, 127, 73],131071,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c12 : WindowCover.Covers (256629690481337683921694219059593216,160214354729772809968659186832434059,[74167, 24481, 15823, 8191, 991],74167,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c13 : WindowCover.Covers (501506236468349611932179505566711808,313094568902996657685202082198782741,[126583, 28031, 12241, 8191, 991, 127],126583,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c14 : WindowCover.Covers (2620595646611160075991485775872,1636042994345187383447451478697,[18541, 15823, 12241, 8191, 991],18541,4) :=
  WindowCover.node (WindowCover.add c2 (WindowCover.add c3 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c15 : WindowCover.Covers (3961845387002698697561931251712,2473432995765597731806025155027,[28031, 15823, 12241, 8191, 991, 127],28031,5) :=
  WindowCover.node (WindowCover.add c13 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c16 : WindowCover.Covers (2315316464393486374980720525312,1445446323842754680343708681977,[16381, 15823, 12241, 991, 127, 73],16381,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c17 : WindowCover.Covers (3460113397709762753771090214912,2160183838226877316982744169677,[24481, 15823, 8191, 991, 127, 73],24481,4) :=
  WindowCover.node (WindowCover.add c11 (WindowCover.add c12 (WindowCover.add c10 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c18 : WindowCover.Covers (727009364232711700343976995350876935508937437951802864566272,453868412423618878096034816958389550425853057956989464244757,[4194271, 2727223, 524287, 18541, 16381, 12241, 23],4194271,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c19 : WindowCover.Covers (150836250133354399441235157438509576581721078945021952,94166355112004552335240115183815197741805237962374963,[2373247, 524287, 340903, 131071, 16381, 12241, 23],2373247,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c20 : WindowCover.Covers (466252667155142244134398591849404328457233069167912431910912,291079324789150542449169305594753883274909816134509206197811,[3145721, 2029567, 391711, 131071, 18541, 16381, 43, 23],3145721,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c21 : WindowCover.Covers (76576668393658526368566872662787405736464290129379328,47806443398269681143402746031322185562477069312128929,[1048573, 391711, 131071, 18541, 16381, 991, 43, 23],1048573,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c22 : WindowCover.Covers (148218013910683221255533258135780697867527095263952896,92531831268300825931215548230359235060868340242033291,[2029567, 524287, 391711, 131071, 18541, 16381, 43, 23],2029567,4) :=
  WindowCover.node (WindowCover.add c20 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c23 : WindowCover.Covers (85819188783476535816330649789942676878607032648728576,53576520907841019401924744071914625431173889158600929,[786431, 783421, 131071, 18541, 16381, 991, 43, 23],786431,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c24 : WindowCover.Covers (73029341175404431512288949242292299576819843072,45591907667153055765695613020097013333813734773,[524287, 391711, 131071, 18541, 16381, 991, 43, 23],524287,4) :=
  WindowCover.node (WindowCover.add c21 (WindowCover.add c22 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c25 : WindowCover.Covers (879304807555332633716833401477505913942037017450016454336541884416,548945696094666200979000611991202938297573751041201694640987363809,[4194271, 2029567, 1048573, 528383, 18541, 16381, 12241, 23],4194271,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c26 : WindowCover.Covers (146619482781369112723307999066953317081931579392,91534037947841252348981179091237964451150131733,[786431, 524287, 131071, 18541, 16381, 12241, 991, 43, 23],786431,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c27 : WindowCover.Covers (105382753249109049769877624329372696652638322688,65790057039846374782408837568438916690872128021,[565247, 524287, 131071, 18541, 16381, 12241, 991, 43],565247,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c28 : WindowCover.Covers (98509964993732372610972561873109259914422779904,61499393555180561854646780647972408730825794069,[528383, 524287, 131071, 18541, 16381, 12241, 991, 23],528383,5) :=
  WindowCover.node (WindowCover.add c25 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c29 : WindowCover.Covers (121225137646979070277852079292450443624448,75680454354593476086377421734185515391667,[340903, 131071, 18541, 16381, 12241, 23],340903,4) :=
  WindowCover.node (WindowCover.add c19 (WindowCover.add c18 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c30 : WindowCover.Covers (139292414046105254196718119129738425401344,86959828618968343227460556947048111690379,[391711, 131071, 18541, 16381, 991, 43, 23],391711,4) :=
  WindowCover.node (WindowCover.add c24 (WindowCover.add c23 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c31 : WindowCover.Covers (129682705389791563553051061568667916435456,80960501542120870199184878983097576294843,[364687, 131071, 18541, 16381, 12241, 43],364687,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c32 : WindowCover.Covers (186436313351146841333145140415132289990656,116391696090109942701878714205363171659243,[524287, 131071, 18541, 16381, 12241, 991, 43, 23],524287,4) :=
  WindowCover.node (WindowCover.add c26 (WindowCover.add c27 (WindowCover.add c28 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c33 : WindowCover.Covers (355599047376912768045702248411430912,221999965839530529465500220690887189,[131071, 18541, 16381, 12241, 991, 43, 23],131071,4) :=
  WindowCover.node (WindowCover.add c29 (WindowCover.add c30 (WindowCover.add c31 (WindowCover.add c32 WindowCover.empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c34 : WindowCover.Covers (255586815302156052032848491045715968,159561999083280455549712593103176213,[94207, 18541, 16381, 12241, 991, 43],94207,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c35 : WindowCover.Covers (265679195491991527932583082446553088,165862705364021836706579183126675693,[97927, 18541, 16381, 991, 43, 23],97927,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c36 : WindowCover.Covers (48790267550058556569395481267747266495168643072,30459651458777239017433627373585377767665094043,[391711, 322351, 131071, 16381, 991, 127, 43],391711,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c37 : WindowCover.Covers (124556479122565958074798528683694312390656,77760521044283257343892888822589556503813,[322351, 131071, 16381, 12241, 991, 127, 43],322351,5) :=
  WindowCover.node (WindowCover.add c36 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c38 : WindowCover.Covers (34600564664301355189781709760801442991972424936632914804736,21600965149154571291066638677653364281586975644528554513851,[2029567, 1048573, 131071, 66047, 24481, 16381, 127, 73, 23],2029567,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c39 : WindowCover.Covers (16258500721177299821094206799276378635158683648,10150118035223231358159328273781048134328707561,[524287, 131071, 66047, 24481, 16381, 991, 127, 73, 23],524287,5) :=
  WindowCover.node (WindowCover.add c38 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c40 : WindowCover.Covers (10319922260178751025864575995326809437799565664190464,6442686147433849171427549585331330241877020930079887,[565247, 524287, 131071, 74167, 24481, 16381, 991, 43],565247,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c41 : WindowCover.Covers (18257335293851107878072237310573074894204960768,11398001488612675823892120763721577013017355121,[524287, 131071, 74167, 24481, 16381, 991, 43, 23],524287,4) :=
  WindowCover.node (WindowCover.add c40 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c42 : WindowCover.Covers (15496350708836232582011989112242964695112220672,9674323529734914949842009494755478378006198983,[445001, 131071, 24481, 16381, 991, 43, 23],445001,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c43 : WindowCover.Covers (11871335279493366394169498420951087043254943744,7411232591066585718112971797345684269243096649,[340903, 131071, 74167, 24481, 16381, 23],340903,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c44 : WindowCover.Covers (9181362841313519939533990476135207441997145813014668115968,5731882433447596281418034157547143079412714339624018741737,[2029567, 524287, 195071, 131071, 94207, 24481, 16381, 73, 43],2029567,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c45 : WindowCover.Covers (15078939084382901807543955711910257903286616064,9413755291526013466181303465322109266285334529,[340903, 131071, 94207, 24481, 16381, 127, 73],340903,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c46 : WindowCover.Covers (6612893098560243798356873356585523190026993664,4128402089007763472995260857123731095465444329,[149503, 131071, 94207, 24481, 16381, 991, 127, 43],149503,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c47 : WindowCover.Covers (11594502101210667181986371596847241697582645248,7238420997473883573478985322670931425195952761,[262127, 131071, 94207, 24481, 16381, 991, 73],262127,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c48 : WindowCover.Covers (8628466679970729065664276537188644984247549952,5386724841005420817245530395109016866039742953,[195071, 131071, 94207, 24481, 16381, 991, 73, 43],195071,5) :=
  WindowCover.node (WindowCover.add c44 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c49 : WindowCover.Covers (44232215181936562221458110529387328700416,27614175561746342702121434734578778321943,[131071, 94207, 24481, 16381, 991, 127, 73, 43],131071,4) :=
  WindowCover.node (WindowCover.add c45 (WindowCover.add c46 (WindowCover.add c47 (WindowCover.add c48 WindowCover.empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c50 : WindowCover.Covers (264103059611066111684466151205634048,164880333526426773056413362403777513,[73727, 24481, 16381, 991, 127, 73, 43, 23],73727,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c51 : WindowCover.Covers (469516550419673087439050935476682752,293122332329299762248255806198889449,[131071, 24481, 16381, 991, 127, 73, 43, 23],131071,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c52 : WindowCover.Covers (359817493107264116570112521108717568,224635952388256542015781911828397193,[100447, 24481, 16381, 991, 127, 23],100447,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c53 : WindowCover.Covers (265679195491991527932583082446553088,165864333238223371048259251690709873,[74167, 24481, 16381, 991, 43, 23],74167,4) :=
  WindowCover.node (WindowCover.add c41 (WindowCover.add c42 (WindowCover.add c43 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c54 : WindowCover.Covers (337465020614140031596817859873865728,210681047384595697767785663759174633,[94207, 24481, 16381, 991, 127, 73, 43],94207,4) :=
  WindowCover.node (WindowCover.add c49 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c55 : WindowCover.Covers (72283016555332073849536764140488054800384,45126148950831411968003785649978896005059,[391711, 50221, 16381, 991, 127, 23],391711,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c56 : WindowCover.Covers (17772150202380655208084097145823593573197545472,11095137872578138260589616418756620935884153263,[391711, 131071, 94207, 25111, 16381, 991, 127],391711,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c57 : WindowCover.Covers (346149072692683787005117641416245248,216102764628674587093944928828750223,[94207, 25111, 16381, 12241, 991, 127],94207,4) :=
  WindowCover.node (WindowCover.add c56 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c58 : WindowCover.Covers (359817493107264116570112521108717568,224636125041580947173232828191249303,[97927, 25111, 16381, 991, 127, 23],97927,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c59 : WindowCover.Covers (5277476278865251618787254368172205852486548380709218680832,3294704364888431326273172049696166781136985489017568152319,[2029567, 524287, 131071, 97927, 94207, 28031, 16381, 127, 43],2029567,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c60 : WindowCover.Covers (37839277831422293462887992991936816349184,23623125452931687899118540574567816899841,[97927, 94207, 28031, 16381, 991, 127, 43],97927,5) :=
  WindowCover.node (WindowCover.add c59 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c61 : WindowCover.Covers (358377164934544899046059297227145216,223738322639020071979358084579155759,[74167, 33023, 16381, 12241, 991, 23],74167,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c62 : WindowCover.Covers (3674306563059228377686795616256,2293914089490957010561263269489,[25111, 16381, 12241, 991, 127, 23],25111,4) :=
  WindowCover.node (WindowCover.add c57 (WindowCover.add c58 (WindowCover.add c55 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c63 : WindowCover.Covers (3582127002103218745720298274816,2236362981355904526922475652119,[24481, 16381, 991, 127, 73, 43, 23],24481,4) :=
  WindowCover.node (WindowCover.add c50 (WindowCover.add c51 (WindowCover.add c52 (WindowCover.add c53 (WindowCover.add c54 (WindowCover.add c39 WindowCover.empty)))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c64 : WindowCover.Covers (2713005427375127930036180484096,1693738247511123966899620974059,[18541, 16381, 12241, 991, 43, 23],18541,4) :=
  WindowCover.node (WindowCover.add c33 (WindowCover.add c34 (WindowCover.add c35 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c65 : WindowCover.Covers (5169078618180806790654631870464,3227155550931744586519762156873,[35327, 16381, 12241, 991, 127, 73, 43],35327,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c66 : WindowCover.Covers (4831964795255971565177155878912,3016682926894981217783624584777,[33023, 16381, 12241, 991, 127, 73, 23],33023,5) :=
  WindowCover.node (WindowCover.add c61 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c67 : WindowCover.Covers (4101551512252161909975957897216,2560658908148660585521993178569,[28031, 16381, 12241, 991, 127, 43, 23],28031,5) :=
  WindowCover.node (WindowCover.add c60 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c68 : WindowCover.Covers (3930653532574988497060292984832,2453960980685579155537701214937,[26863, 16381, 12241, 991, 127, 43],26863,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c69 : WindowCover.Covers (2609998425925872722251396153344,1629427167944335159785801160363,[17837, 16381, 12241, 127, 73, 43, 23],17837,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c70 : WindowCover.Covers (2675840969465879602227465682944,1670535102326515505242078029913,[18287, 16381, 12241, 991, 73, 43, 23],18287,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c71 : WindowCover.Covers (267787503110961061483507011192619008,167181467892489013908575634121362073,[66047, 24481, 18541, 8191, 991, 23],66047,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c72 : WindowCover.Covers (133893751555480530741753505596309504,83589468321250998626779311181276057,[33023, 24481, 18541, 8191, 991, 23],33023,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c73 : WindowCover.Covers (467895880741012702711870360768319895269606769658637058048,292106147765053617264064111655342729345954929544313099683,[524221, 131071, 94207, 50221, 24481, 991, 127],524221,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c74 : WindowCover.Covers (275771489116606923183741164618514432,172167529878132772296118119665843969,[50221, 24481, 8191, 991, 127, 23],50221,4) :=
  WindowCover.node (WindowCover.add c73 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c75 : WindowCover.Covers (5491049522452449587506295341056,3428197962568104424366661748389,[25111, 24481, 8191, 991, 127, 23],25111,4) :=
  WindowCover.node (WindowCover.add c74 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c76 : WindowCover.Covers (165608926100300813700169728,103396511050065561742239239,[18541, 12241, 8191, 991, 43, 23],18541,4) :=
  WindowCover.node (WindowCover.add c71 (WindowCover.add c72 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c77 : WindowCover.Covers (146316763422237511057932288,91350965293734101013948599,[16381, 12241, 991, 127, 73, 43, 23],16381,4) :=
  WindowCover.node (WindowCover.add c62 (WindowCover.add c63 (WindowCover.add c64 (WindowCover.add c65 (WindowCover.add c66 (WindowCover.add c67 (WindowCover.add c68 (WindowCover.add c69 (WindowCover.add c70 (WindowCover.add c37 WindowCover.empty)))))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c78 : WindowCover.Covers (159321110116339440987144192,99470555396150122690055623,[17837, 12241, 8191, 127, 73, 43, 23],17837,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c79 : WindowCover.Covers (218662373464974895966322688,136521761879977078745038499,[24481, 8191, 991, 127, 73, 43, 23],24481,4) :=
  WindowCover.node (WindowCover.add c75 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c80 : WindowCover.Covers (8931556795399677149184,5576641553857157744579,[12241, 8191, 991, 127, 73, 43, 23],12241,4) :=
  WindowCover.node (WindowCover.add c76 (WindowCover.add c77 (WindowCover.add c78 (WindowCover.add c79 (WindowCover.add c14 (WindowCover.add c15 (WindowCover.add c16 (WindowCover.add c17 WindowCover.empty)))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c81 : WindowCover.Covers (1489882632745001520243226998888302853249967325184,930126966027812037139308105675323403366794487319,[1048573, 262111, 131071, 12241, 8831, 991, 127, 73, 43],1048573,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c82 : WindowCover.Covers (1420865511394523915568407188131980054102016,887040736341496526364218900997187037399203,[524287, 262111, 131071, 12241, 8831, 991, 127, 73, 43],524287,5) :=
  WindowCover.node (WindowCover.add c81 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c83 : WindowCover.Covers (1847983824839911110185463786713101759414272,1153690032623679244011664203359050374118219,[524287, 340903, 131071, 12241, 8831, 8191, 127, 73],524287,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c84 : WindowCover.Covers (1744116953276616866828794705082713774863512314048413696,1088844282967972736412719560664046569690675280945331561,[1048447, 783421, 524287, 131071, 8831, 991, 127, 73, 43],1048447,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c85 : WindowCover.Covers (2226280284797487008060527665910216683809635565568,1389858432398381887149718428104488607901339485341,[1048447, 524287, 391711, 131071, 8831, 991, 127, 73, 43],1048447,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c86 : WindowCover.Covers (1663522609873467131253810112740654543538174820352,1038530591406120420405341958786706976786308970263,[783421, 524287, 131071, 8831, 8191, 991, 127, 73, 43],783421,5) :=
  WindowCover.node (WindowCover.add c84 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c87 : WindowCover.Covers (1200114833051312890256532768749427636108099846144,749226578356573742044127466959588023886283955549,[565183, 524287, 391711, 131071, 8191, 991, 127, 73, 43],565183,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c88 : WindowCover.Covers (2289037386038423328888955628870826027122688,1429039015570810914716801040192848618955427,[565183, 391711, 131071, 8191, 991, 127, 73, 43],565183,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c89 : WindowCover.Covers (2141598595962166389573049734544767362400566378496,1336992381774557114058679506822684953480192511613,[699007, 565183, 524287, 131071, 12241, 8191, 991, 73],699007,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c90 : WindowCover.Covers (3063768363111962079937639818921625163661312,1912702421827760114074221727139620852838659,[565183, 524287, 131071, 12241, 8191, 991, 127, 73, 43],565183,5) :=
  WindowCover.node (WindowCover.add c89 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c91 : WindowCover.Covers (4050074641246785699681795006353375232,2528453643458509747668986930238256669,[391711, 131071, 8831, 8191, 991, 127, 73, 43],391711,5) :=
  WindowCover.node (WindowCover.add c88 (WindowCover.add c85 (WindowCover.add c86 (WindowCover.add c87 WindowCover.empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c92 : WindowCover.Covers (2710085890568778830658735634101829632,1691899162751501613361038707801618269,[262111, 131071, 12241, 8831, 991, 127, 73, 43],262111,5) :=
  WindowCover.node (WindowCover.add c82 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c93 : WindowCover.Covers (3524749421768018932696273396898463744,2200493303522077114274556117849670837,[340903, 131071, 12241, 8831, 8191, 127, 73],340903,5) :=
  WindowCover.node (WindowCover.add c83 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c94 : WindowCover.Covers (4619616387672114938699547429121818624,2884020149827021864529579792871116317,[391711, 149503, 8831, 8191, 991, 127, 43],391711,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c95 : WindowCover.Covers (10339419372515485100486569230336,6454895684467655357314415296579,[131071, 12241, 8831, 8191, 991, 127, 73, 43],131071,5) :=
  WindowCover.node (WindowCover.add c91 (WindowCover.add c92 (WindowCover.add c93 (WindowCover.add c90 WindowCover.empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c96 : WindowCover.Covers (7724904329770633124698247921664,4822642458612996667269867070123,[97927, 8831, 8191, 991, 127, 73, 43],97927,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c97 : WindowCover.Covers (11793400221775475192742493028352,7362622315500514064015510906947,[149503, 12241, 8831, 8191, 991, 127, 43],149503,5) :=
  WindowCover.node (WindowCover.add c94 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c98 : WindowCover.Covers (20676314472723227162618527481856,12908264701966885225267516901539,[262111, 12241, 8831, 991, 127, 73, 43],262111,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c99 : WindowCover.Covers (7923690774005397395123862503424,4946745708949520318576657485603,[100447, 12241, 8831, 8191, 991, 127],100447,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c100 : WindowCover.Covers (144996371024284309588784163529519653715968,90520785266545185482636245476784506019987,[262111, 131071, 35323, 18541, 6121, 991, 43],262111,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c101 : WindowCover.Covers (4220464992612969541729687437312,2634853375556193514440477170227,[35323, 18541, 8191, 6121, 991, 43],35323,5) :=
  WindowCover.node (WindowCover.add c100 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c102 : WindowCover.Covers (78883509616969948581593088,49247321562112560042377149,[12241, 8831, 8191, 991, 127, 73, 43],12241,5) :=
  WindowCover.node (WindowCover.add c95 (WindowCover.add c96 (WindowCover.add c97 (WindowCover.add c98 (WindowCover.add c99 WindowCover.empty))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c103 : WindowCover.Covers (6443678289247667748864,4023145295491590559789,[8831, 8191, 6121, 991, 127, 73, 43],8831,5) :=
  WindowCover.node (WindowCover.add c102 (WindowCover.add c101 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c104 : WindowCover.Covers (5007061118900142756774073009881259150600218594825499456749514778037115158528,3125883617510823554110370480266553211150737293060207208973201697603682674411,[67631071, 64946143, 1048573, 131071, 16381, 9343, 6121, 127, 23],67631071,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c105 : WindowCover.Covers (2777618843326785550164239349767224862791844484349083007769801091173975838913506312192,1734053773261426986643478479467757933311031064818275302638053694342510119543817103389,[536866807, 67631071, 2029567, 1048573, 16381, 9343, 6121, 127, 23],536866807,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c106 : WindowCover.Covers (76499716205440528226046470104852606460563614739256847312718336622592,47758397112947955610635761237154651230631569008111393323241232929237,[67108351, 2113471, 2029567, 1048573, 16381, 9343, 6121, 127, 23],67108351,5) :=
  WindowCover.node (WindowCover.add c105 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c107 : WindowCover.Covers (1139943299538044507873572429626234994722618352172570819690496,711661013887048954766237084817575851783805103601955490207787,[2113471, 2029567, 1048573, 131071, 16381, 9343, 6121, 127, 23],2113471,5) :=
  WindowCover.node (WindowCover.add c106 (WindowCover.add c104 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c108 : WindowCover.Covers (265756040668919387826285250322006643208435531776,165910353698502930971714246170956212668983190891,[1048573, 131071, 33023, 16381, 9343, 6121, 991, 127, 23],1048573,5) :=
  WindowCover.node (WindowCover.add c107 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c109 : WindowCover.Covers (198571268018862105420543116846582445181828595712,123967148961664057608040145597630274854858587129,[783487, 524287, 131071, 33023, 16381, 9343, 991, 127, 23],783487,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c110 : WindowCover.Covers (227322090806268826696307916275643659369444278272,141916181144981931031665648147889792089394907609,[896927, 524287, 131071, 33023, 16381, 6121, 991, 127, 23],896927,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c111 : WindowCover.Covers (394039859974929490443890247492437039657691119616,245997466973433950119301379200217119257778183611,[1554733, 524287, 131071, 33023, 16381, 9343, 991, 23],1554733,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c112 : WindowCover.Covers (483408343933309945060853719863656448,301790614364264325896685353291320441,[131071, 33023, 16381, 9343, 6121, 991, 127, 23],131071,5) :=
  WindowCover.node (WindowCover.add c108 (WindowCover.add c109 (WindowCover.add c110 (WindowCover.add c111 WindowCover.empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c113 : WindowCover.Covers (5446399394148925339696877273088,3400232637546953454574592132359,[48767, 16381, 9343, 6121, 991, 43, 23],48767,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c114 : WindowCover.Covers (111679777603119368021999616,69724047768920652379161977,[16381, 9343, 6121, 991, 127, 43, 23],16381,4) :=
  WindowCover.node (WindowCover.add c113 (WindowCover.add c112 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c115 : WindowCover.Covers (107875766133058288339648512,67348977952971826054299491,[15823, 9343, 8191, 6121, 991, 127],15823,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c116 : WindowCover.Covers (8658692701176553537536,5406258093262224569473,[11867, 8191, 6121, 991, 127, 73],11867,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem close2 : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro p hp high residue far T allowed balance st mem inv
  have whole : WindowCover.Closed [(8931556795399677149184,5576641553857157744579,[12241, 8191, 991, 127, 73, 43, 23],12241,4),
    (6443678289247667748864,4023145295491590559789,[8831, 8191, 6121, 991, 127, 73, 43],8831,5),
    (111679777603119368021999616,69724047768920652379161977,[16381, 9343, 6121, 991, 127, 43, 23],16381,4),
    (107875766133058288339648512,67348977952971826054299491,[15823, 9343, 8191, 6121, 991, 127],15823,4),
    (8658692701176553537536,5406258093262224569473,[11867, 8191, 6121, 991, 127, 73],11867,5)] := (WindowCover.add c80 (WindowCover.add c103 (WindowCover.add c114 (WindowCover.add c115 (WindowCover.add c116 WindowCover.empty)))))
  exact whole st mem p hp high residue far T allowed balance inv
end WindowCover

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := WindowCover.close2
