import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

open private WindowCover.Covers WindowCover.Closed WindowCover.add WindowCover.empty WindowCover.node
  from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1

namespace WindowCover

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c0 : WindowCover.Covers (10024916263480982741387048478020141880190412721152156525738410710051727788497436672,6258505873499386472360099852119401683932080240320459523440513430390566123740033061,[1604452351, 536866807, 306151423, 1048447, 524287, 94207, 991, 127, 43],1604452351,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1 : WindowCover.Covers (6248185713327423724819375924988604385922214486025544824492494938267713536,3900711585232602817483172395014553899913279656081515831466729192003637211,[536866807, 306151423, 1048447, 524287, 94207, 12241, 991, 127, 43],536866807,4) :=
  WindowCover.node (WindowCover.add c0 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2 : WindowCover.Covers (11638241776584973241294842584100681422499515906048609405728980992,7265697067452715171275568159710335565434351124042421627058662973,[306151423, 67108351, 1048447, 524287, 94207, 12241, 991, 127, 43],306151423,4) :=
  WindowCover.node (WindowCover.add c1 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3 : WindowCover.Covers (7819443693643028896494972361192645330741862249376409444474159104,4881640209407611006360785080568811378888933731949053606839397437,[205695487, 67108351, 1048447, 524287, 94207, 12241, 991, 127],205695487,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c4 : WindowCover.Covers (38014658316875812543321185349445513023318538952961425408,23732364188464723129101928622132635213765938053609574851,[67108351, 1048447, 524287, 94207, 12241, 9343, 991, 127, 43],67108351,4) :=
  WindowCover.node (WindowCover.add c2 (WindowCover.add c3 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c5 : WindowCover.Covers (10026121034198460960455056398401725456940908684712452479111628113060238003311476736,6259258006644944543197745791858241171872028985569652260793907073266390282072873199,[1604452351, 536866807, 306151423, 1048573, 94207, 8191, 991, 127, 43],1604452351,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c6 : WindowCover.Covers (6248936605503172312626617906819413891164845688550838609828425813582675968,3901180363968904517001605734727264064367361811151506275423137868720908049,[536866807, 306151423, 1048573, 94207, 12241, 8191, 991, 127, 43],536866807,4) :=
  WindowCover.node (WindowCover.add c5 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7 : WindowCover.Covers (7820383415885237400532328879129167002118672043131961868237668352,4882226873937516055435083980675494568629321186584553141631772983,[205695487, 67108351, 1048573, 94207, 12241, 8191, 991, 127],205695487,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c8 : WindowCover.Covers (11639640432945469619396954610796899724083604901405710687609552896,7266570242568385340689549716802037389447624783313352198775697207,[306151423, 67108351, 1048573, 94207, 12241, 8191, 991, 127, 43],306151423,4) :=
  WindowCover.node (WindowCover.add c6 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c9 : WindowCover.Covers (38019226828569216844135778414007637358183919149125730304,23735216290562155383774093112093871892431559213472452809,[67108351, 1048573, 94207, 12241, 9343, 8191, 991, 127, 43],67108351,4) :=
  WindowCover.node (WindowCover.add c7 (WindowCover.add c8 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c10 : WindowCover.Covers (56811145789200147509556324564960058460105360215998726144,35466919034094677127712578004990506517862951866618470089,[100278271, 1048573, 131071, 94207, 9343, 8191, 991, 127, 43],100278271,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c11 : WindowCover.Covers (59570349517890020273800456136431038579395757350969352275361792,37189477376713742855593012087699564692796745663507751421997693,[16777183, 4194271, 1566847, 94207, 9343, 8191, 991, 127, 43],16777183,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c12 : WindowCover.Covers (38882793671343029863755261548302840076636942205145111804772352,24274339715020102999100358226844312339758287905828416061175133,[8454143, 4194271, 2029567, 524287, 94207, 12241, 9343, 8191, 127],8454143,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c13 : WindowCover.Covers (4599258502261498013726198837907520865109104151188471808,2871295140739883746832808272446339308402789958228576931,[4194271, 2029567, 524287, 94207, 12241, 9343, 8191, 127, 43],4194271,4) :=
  WindowCover.node (WindowCover.add c12 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c14 : WindowCover.Covers (3449463614722899243238112754914350416671293928644804608,2153483506769926845444809949478269509902467635064295381,[3145721, 2029567, 131071, 94207, 12241, 9343, 8191, 127, 43],3145721,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c15 : WindowCover.Covers (846553655685008692602350975064707796911945416704,528499457595293481777701792899376779216240848701,[1566847, 524287, 131071, 94207, 9343, 8191, 991, 127, 43],1566847,4) :=
  WindowCover.node (WindowCover.add c11 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c16 : WindowCover.Covers (566534949756614748103720061759341629461917335552,353684987589132616055103084146619425836160975159,[1048573, 131071, 94207, 12241, 9343, 8191, 991, 127, 43],1048573,4) :=
  WindowCover.node (WindowCover.add c9 (WindowCover.add c10 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c17 : WindowCover.Covers (1096557043096274636868137983875991081434180747264,684575493748468743872965831832597204234726358461,[2029567, 524287, 131071, 94207, 12241, 9343, 8191, 127, 43],2029567,4) :=
  WindowCover.node (WindowCover.add c13 (WindowCover.add c14 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c18 : WindowCover.Covers (540290861452424672082008577133651634946048,337301253788846953006708244582513020873283,[524287, 131071, 94207, 12241, 9343, 8191, 991, 127, 43],524287,4) :=
  WindowCover.node (WindowCover.add c15 (WindowCover.add c16 (WindowCover.add c17 (WindowCover.add c4 WindowCover.empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c19 : WindowCover.Covers (810436292178637008123012865700477452419072,505952202359426608136418739154833702758979,[786431, 131071, 94207, 12241, 9343, 8191, 991, 127, 43],786431,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c20 : WindowCover.Covers (1080449815956252560796809632642026499473408,674520801834024534918897929774726493686723,[1048447, 131071, 94207, 12241, 9343, 991, 127, 43],1048447,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c21 : WindowCover.Covers (924304965554810249864905908720649516351488,577040059465653603883841876088210572211043,[896927, 131071, 94207, 12241, 8191, 991, 127, 43],896927,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c22 : WindowCover.Covers (784318716356473901415923583895676909518848,489647081355044395384620556574111293084483,[761087, 131071, 94207, 12241, 9343, 8191, 127, 43],761087,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c23 : WindowCover.Covers (403668239443306299496818053753236673789952,252008177625771817361885175855324961174499,[391711, 131071, 94207, 9343, 8191, 991, 127, 43],391711,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c24 : WindowCover.Covers (720343846287033968320275595636443256455168,449707769803906146977438139646584178477763,[699007, 131071, 94207, 12241, 9343, 8191, 991],699007,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c25 : WindowCover.Covers (331563899971856852287765660080828399908948955535245312,206993909137152704315735476466875367422584196631389193,[783421, 524287, 262111, 94207, 9343, 991, 127, 43],783421,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c26 : WindowCover.Covers (299274353382228800554832867173703784912062081541341184,186835690269570123921675772614432352101035121522831529,[528383, 524287, 524221, 94207, 12241, 9343, 991, 127],528383,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c27 : WindowCover.Covers (1080313803520619640209245947347390013898752,674437818971886548179224635203680545505449,[524221, 94207, 12241, 9343, 991, 127, 43],524221,4) :=
  WindowCover.node (WindowCover.add c26 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c28 : WindowCover.Covers (807237927070342260541610517161318748782592,503956752032628703683813241133546557960259,[391711, 262111, 94207, 9343, 991, 127, 43],391711,4) :=
  WindowCover.node (WindowCover.add c25 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c29 : WindowCover.Covers (1128669314867146599194687176471769843490267070464,704625952780364819974211984475751504229710085021,[699007, 524287, 391711, 94207, 9343, 8191, 991],699007,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c30 : WindowCover.Covers (1030523035912370056308762697474768896,643352312357252712744562128342898109,[131071, 94207, 12241, 9343, 8191, 991, 127, 43],131071,4) :=
  WindowCover.node (WindowCover.add c18 (WindowCover.add c19 (WindowCover.add c20 (WindowCover.add c21 (WindowCover.add c22 (WindowCover.add c23 (WindowCover.add c24 WindowCover.empty))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c31 : WindowCover.Covers (3079744258448076625799698286081212416,1922684481126807740551954100108528669,[391711, 94207, 9343, 8191, 991, 127, 43],391711,4) :=
  WindowCover.node (WindowCover.add c29 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c32 : WindowCover.Covers (1545595859465006676860060166323699712,964913120523424785264965224008605557,[196583, 94207, 12241, 9343, 991, 127, 43],196583,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c33 : WindowCover.Covers (2060794479286675569146746888431599616,1286552463506587008493029915252690269,[262111, 94207, 12241, 9343, 991, 127, 43],262111,4) :=
  WindowCover.node (WindowCover.add c27 (WindowCover.add c28 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c34 : WindowCover.Covers (2680278206136097730071124562224873472,1673297169774584168372557340971526837,[340903, 94207, 12241, 9343, 8191, 127],340903,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c35 : WindowCover.Covers (1154904096918028734674886857280454656,721003612656264224944964756463417889,[146891, 94207, 9343, 8191, 991, 127, 43],146891,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c36 : WindowCover.Covers (1495969231331775477248999755660394496,933931135220810331092465768338774909,[190271, 94207, 12241, 9343, 8191, 127, 43],190271,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c37 : WindowCover.Covers (27621823028771786101663059496515803788908837468478256682369024,17244169798851764130741877787767820870908128726565208491397237,[11184127, 4194271, 1048447, 524287, 97927, 9343, 991, 23],11184127,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c38 : WindowCover.Covers (2469734165128634624144417830028036498590577420830507008,1541843167450777707615612536210275587080523023975425931,[4194271, 1048447, 524287, 97927, 9343, 991, 127, 43, 23],4194271,4) :=
  WindowCover.node (WindowCover.add c37 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c39 : WindowCover.Covers (1761266732403840175080887636535775477384459206688505856,1099550249302327759360847571341042087967924261112829483,[2991103, 1048447, 524287, 131071, 97927, 9343, 991, 43],2991103,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c40 : WindowCover.Covers (27625142554109833620518367099273938661861432650615118272397312,17246242164354889536490068661127426788450679207628673994441183,[11184127, 4194271, 1048573, 97927, 9343, 8191, 991, 23],11184127,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c41 : WindowCover.Covers (2470030971937180406064591454896969943643476956863791104,1542028462691356199414587178876583464087154876516394529,[4194271, 1048573, 97927, 9343, 8191, 991, 127, 43, 23],4194271,4) :=
  WindowCover.node (WindowCover.add c40 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c42 : WindowCover.Covers (1339473190788643265613687882387149766266450773568126976,836226547585192041198680622311238370229866730617725583,[2029567, 1175123, 524287, 131071, 9343, 8191, 127, 43, 23],2029567,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c43 : WindowCover.Covers (441680168183482796140357030468543198388841086976,275738783990102561326021618890500009819695412053,[786431, 524287, 131071, 97927, 9343, 8191, 991, 127, 43, 23],786431,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c44 : WindowCover.Covers (588835002863103447784125071055963108398925348864,367606949443843210802452329906740786916373077461,[1048447, 524287, 131071, 97927, 9343, 991, 127, 43, 23],1048447,4) :=
  WindowCover.node (WindowCover.add c38 (WindowCover.add c39 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c45 : WindowCover.Covers (427446334638507276342865055853834286722013200384,266852659534879967971681960472710232650598109781,[761087, 524287, 131071, 97927, 9343, 8191, 127, 43, 23],761087,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c46 : WindowCover.Covers (588905767660557161305845556725212371454087135232,367651127619401845854640098094897412229003532799,[1048573, 131071, 97927, 9343, 8191, 991, 127, 43, 23],1048573,4) :=
  WindowCover.node (WindowCover.add c41 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c47 : WindowCover.Covers (1139856892369352736914306815610224764592035201024,711607676460414817171207288352996554598851976021,[2029567, 524287, 131071, 97927, 9343, 8191, 127, 43, 23],2029567,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c48 : WindowCover.Covers (724122693334811665190164046633566126698148134912,452066504980488950336600963020207811188594224679,[1289333, 524287, 131071, 97927, 8191, 991, 127, 43],1289333,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c49 : WindowCover.Covers (659979459071409908716380965006912685983643205632,412022144420554749460688226755381009954274350449,[1175123, 524287, 131071, 9343, 8191, 991, 127, 43, 23],1175123,5) :=
  WindowCover.node (WindowCover.add c42 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c50 : WindowCover.Covers (438229541869549336795510491168007704651428265984,273584572000957690209818065334672185051429399381,[780287, 524287, 131071, 97927, 9343, 8191, 991, 43, 23],780287,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c51 : WindowCover.Covers (842438064925160972862924633919798275735552,525930995790669158926354494562138694683819,[786431, 131071, 97927, 9343, 8191, 991, 127, 43, 23],786431,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c52 : WindowCover.Covers (561625376616773981908616422613198850490368,350620440941548033236255461560518354209963,[524287, 131071, 97927, 9343, 8191, 991, 127, 43, 23],524287,4) :=
  WindowCover.node (WindowCover.add c43 (WindowCover.add c44 (WindowCover.add c45 (WindowCover.add c46 (WindowCover.add c47 (WindowCover.add c48 (WindowCover.add c49 (WindowCover.add c50 WindowCover.empty)))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c53 : WindowCover.Covers (748788130298877616016346260715497783820288,467465610555342142888103694005445973715243,[699007, 131071, 97927, 9343, 8191, 991, 23],699007,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c54 : WindowCover.Covers (815289181973471214948396789271992276615168,508982026132404518844987498207489853173163,[761087, 131071, 97927, 9343, 8191, 127, 43, 23],761087,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c55 : WindowCover.Covers (1123113637663084884231805936920095650480128,701155949782930362191800158895301212725803,[1048447, 131071, 97927, 9343, 991, 127, 43, 23],1048447,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c56 : WindowCover.Covers (960803081127414424982703229335043370385408,599825935474997192008374997608353908997323,[896927, 131071, 97927, 8191, 991, 127, 43, 23],896927,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c57 : WindowCover.Covers (860719426843308755713671642945976352636928,537343997534196003450841914061366801108253,[803497, 131071, 97927, 8191, 991, 127, 23],803497,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c58 : WindowCover.Covers (1122972254491839760173350852707150234386432,701069690134065770097200110942826167691489,[524221, 97927, 9343, 991, 127, 43, 23],524221,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c59 : WindowCover.Covers (1071215394242809261147721142984769536,668756694218143942604442722326737749,[131071, 97927, 9343, 8191, 991, 127, 43, 23],131071,4) :=
  WindowCover.node (WindowCover.add c51 (WindowCover.add c52 (WindowCover.add c53 (WindowCover.add c54 (WindowCover.add c55 (WindowCover.add c56 (WindowCover.add c57 WindowCover.empty))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c60 : WindowCover.Covers (2142169261289758461440669893112365056,1337355218760915282098962290604203509,[262111, 97927, 9343, 991, 127, 43, 23],262111,4) :=
  WindowCover.node (WindowCover.add c58 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c61 : WindowCover.Covers (1154904096918028734674886857280454656,721003709567029615043574898602388309,[141311, 97927, 9343, 8191, 991, 127, 43],141311,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c62 : WindowCover.Covers (1594269785962930970692506857332801536,995300540148679395349018824049553749,[195071, 97927, 9343, 8191, 991, 43, 23],195071,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c63 : WindowCover.Covers (1606626945967318846080502419834273792,1003015138508788295420109434452755277,[196583, 97927, 9343, 991, 127, 43, 23],196583,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c64 : WindowCover.Covers (1433683669951796758874529489871699968,895046908557523456754174808952681381,[131071, 131063, 12241, 9343, 8191, 991, 23],131071,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c65 : WindowCover.Covers (804104758645991406497051827687192472322048,502000879870634504232292110439568218047283,[524287, 140207, 131071, 12241, 9343, 8191, 991, 43],524287,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c66 : WindowCover.Covers (248703284266522829990969627095178816877131288341905408,155264342179330065850612948707795981234458379428957929,[783421, 524287, 141311, 131071, 9343, 8191, 991, 127, 43],783421,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c67 : WindowCover.Covers (605502359164959449245227080629855010684928,378013603962289864693975565353867818617827,[391711, 141311, 131071, 9343, 8191, 991, 127, 43],391711,5) :=
  WindowCover.node (WindowCover.add c66 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c68 : WindowCover.Covers (405168680983594710298803612240759937302528,252945471912097844392428676780758385150627,[262111, 141311, 131071, 12241, 9343, 991, 127, 43],262111,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c69 : WindowCover.Covers (810436292178637008123012865700477452419072,505953670896597405461706123220137542779459,[524287, 141311, 131071, 12241, 9343, 8191, 991, 127, 43],524287,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c70 : WindowCover.Covers (231538902859565937996296685846538297659860530784894976,144548599093911388341392762908039176582566159192683837,[1048573, 262111, 146891, 131071, 9343, 991, 127, 43, 23],1048573,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c71 : WindowCover.Covers (220813126073663792919046901645986165649597005824,137852680828050491803043529547336405364782575169,[524287, 262111, 146891, 131071, 9343, 991, 127, 43, 23],524287,5) :=
  WindowCover.node (WindowCover.add c70 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c72 : WindowCover.Covers (518967374433384771290747494874888861734959260519890944,323989465876834548024742310405522635777280642086596619,[1048447, 587563, 524287, 131071, 9343, 991, 127, 43, 23],1048447,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c73 : WindowCover.Covers (494986279179687281859231449604452354084283875328,309018449074521218549666612051465296555076834677,[587563, 524287, 131071, 9343, 8191, 991, 127, 43, 23],587563,5) :=
  WindowCover.node (WindowCover.add c72 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c74 : WindowCover.Covers (842438064925160972862924633919798275735552,525932451625649025806026948687145542784479,[524287, 146891, 131071, 9343, 8191, 991, 127, 43, 23],524287,5) :=
  WindowCover.node (WindowCover.add c73 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c75 : WindowCover.Covers (585989099543432435744160192289244448817152,365831554064859640376592495781640678791279,[364687, 146891, 131071, 9343, 8191, 127, 43],364687,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c76 : WindowCover.Covers (421167614123656831586927226345035868930048,262933623813007936117133420335305672970687,[262111, 146891, 131071, 9343, 991, 127, 43, 23],262111,5) :=
  WindowCover.node (WindowCover.add c71 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c77 : WindowCover.Covers (285987433771791777644373766808601868138495082496,178540996680263491206936035334784869969883969687,[524221, 190271, 131071, 12241, 9343, 127, 43, 23],524221,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c78 : WindowCover.Covers (351094685915520818078596160973353078580733415889264395157504,219187023932176397913219995134614150585671390875930200681943,[1048447, 783421, 524287, 190271, 131071, 9343, 127, 43, 23],1048447,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c79 : WindowCover.Covers (815289181973471214948396789271992276615168,508983918021306585086705385960369565824547,[391711, 190271, 131071, 9343, 8191, 127, 43, 23],391711,5) :=
  WindowCover.node (WindowCover.add c78 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c80 : WindowCover.Covers (545546416922204290633307581155697143840768,340583449881373487912418684743237813765347,[262111, 190271, 131071, 12241, 9343, 127, 43, 23],262111,5) :=
  WindowCover.node (WindowCover.add c77 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c81 : WindowCover.Covers (219088023526213294536866847726876898730459529216,136775848441220232637275043851712425254318288317,[391711, 262111, 195071, 131071, 9343, 991, 43, 23],391711,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c82 : WindowCover.Covers (293202051172694698372032035396104437970445008896,183045081822325417395337278664598490415750355287,[524221, 195071, 131071, 12241, 9343, 991, 43, 23],524221,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c83 : WindowCover.Covers (359951766791290768080578909736555729402648991466692861231104,224716493556419959517371210909199599355117195418947607240343,[1048447, 783421, 524287, 195071, 131071, 9343, 991, 43, 23],1048447,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c84 : WindowCover.Covers (835856517542933152762433035217299851706368,521824144889837636105600466411987384178147,[391711, 195071, 131071, 9343, 8191, 991, 43, 23],391711,5) :=
  WindowCover.node (WindowCover.add c83 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c85 : WindowCover.Covers (778191226384938949061111680896491933663232,485823686154946422230785240379740275799699,[364687, 195071, 131071, 12241, 9343, 8191, 43],364687,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c86 : WindowCover.Covers (559308940053440523999435421245396869971968,349175408505812276492809861994461287158947,[262111, 195071, 131071, 12241, 9343, 991, 43, 23],262111,5) :=
  WindowCover.node (WindowCover.add c81 (WindowCover.add c82 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c87 : WindowCover.Covers (345979721709763671952451123562603547731077170993299456,215994014469073478604716160071223453085842797823827137,[783421, 524287, 196583, 131071, 9343, 991, 127, 43, 23],783421,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c88 : WindowCover.Covers (308700283260999161121514273251514995356787007694045184,192720552642811011013295314911019352648417283399908779,[699007, 524287, 391711, 196583, 131071, 9343, 991, 23],699007,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c89 : WindowCover.Covers (842335228247313663173854452690071737860096,525868816353424917176552416754246996959531,[391711, 196583, 131071, 9343, 991, 127, 43, 23],391711,5) :=
  WindowCover.node (WindowCover.add c87 (WindowCover.add c88 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c90 : WindowCover.Covers (733077997739212015538507062177968037036032,457659491567333096441606818620802234311763,[340903, 196583, 131071, 12241, 9343, 127, 23],340903,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c91 : WindowCover.Covers (157261161399660366431037863769314399780953509200399676997632,98177468207557931275043182223219485229233842676037576203487,[783421, 524287, 340903, 262111, 131071, 9343, 127, 23],783421,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c92 : WindowCover.Covers (200710938136562180608300678691568140158643582810456064,125303137281794533631795690589503729441650030211466401,[524221, 391711, 340903, 131071, 9343, 127, 23],524221,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c93 : WindowCover.Covers (739888932240506179490350832607270852354768904591248683204470142152998912,461909023041238796846057034148639637816304323640756744525685429744592309,[4194271, 1048573, 783421, 364687, 262111, 9343, 127, 43],4194271,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c94 : WindowCover.Covers (168232870334520391995993993799731683486601428446939189346304,105027079105228405977365036375271688456228318272341738127623,[783421, 524287, 364687, 262111, 131071, 9343, 127, 43],783421,4) :=
  WindowCover.node (WindowCover.add c93 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c95 : WindowCover.Covers (214741059524139470165497003913257074075787287626514432,134062118714239733141395286027910521234723498951830163,[524287, 391711, 364687, 262111, 131071, 9343, 127, 43],524287,4) :=
  WindowCover.node (WindowCover.add c94 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c96 : WindowCover.Covers (209610838986235912241567579121119619376649530372262574686208,130859244378172226732190274898424395566347151070751823554389,[729373, 524287, 524221, 131071, 12241, 9343, 127, 43],729373,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c97 : WindowCover.Covers (548142581395934240485049719716486913932115574784,342204437125653682472809213795779124904515534439,[524221, 364687, 131071, 12241, 9343, 127, 43],524221,4) :=
  WindowCover.node (WindowCover.add c96 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c98 : WindowCover.Covers (169038943935565692667993775009508726164445099229168012485678071808,105530244583170734246830302310694826865923580180141510036292985563,[783421, 699007, 524287, 524221, 131071, 9343, 991, 23],783421,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c99 : WindowCover.Covers (184051558440006154294797836697773097559749232744301959758257061888,114902565008750505525291355157730600258516981759214659436875624283,[783421, 761087, 524287, 524221, 131071, 9343, 127, 43, 23],783421,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c100 : WindowCover.Covers (1618922277429641725159880129767364971353865262561301877194352206238933133033472,1010685243173068275618891183712508636075491895891204725192954813049146767811003,[4194271, 2029567, 786431, 783421, 524287, 524221, 9343, 127, 43, 23],4194271,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c101 : WindowCover.Covers (385984093885575786491643872826408247093623222948178343510948313852542976,240968035487708895209415696723580483014924857237695114405567692943337893,[2029567, 786431, 783421, 524287, 524221, 131071, 9343, 127, 43, 23],2029567,5) :=
  WindowCover.node (WindowCover.add c100 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c102 : WindowCover.Covers (440215989889274239891531824196427276928188692871683381765477306680213504,274824793485867515717838682116029088234222083600003262687308376867886981,[2029567, 896927, 783421, 524287, 524221, 131071, 127, 43, 23],2029567,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c103 : WindowCover.Covers (85113612643960998711576188519247505715581898236850979906191982070985668188171142973815259136,53136011184094950108684465380476842225095640633601575706239460812646926364292114931499604971,[6291437, 6267367, 4194271, 2029567, 524221, 9343, 127, 43, 23],6291437,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c104 : WindowCover.Covers (2158558919440598986711878645821488644246937960084221591411833026001972288815104,1347578182306793248194091516202917125667206358536639848009236928838490565305649,[4194271, 2029567, 1048573, 783421, 524221, 9343, 127, 43, 23],4194271,4) :=
  WindowCover.node (WindowCover.add c103 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c105 : WindowCover.Covers (514644476905789368622702258180081941334977311934996488404145707765727232,321290203305125789009363371180097119539296902497869080946185148465249519,[2029567, 1048573, 783421, 524221, 131071, 9343, 127, 43, 23],2029567,4) :=
  WindowCover.node (WindowCover.add c104 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c106 : WindowCover.Covers (194307437646406282799835856288612208237501299470732866714282754048,121305272954124830588428166550172403570048653166567949805411540973,[803497, 783421, 524287, 524221, 131071, 991, 127, 23],803497,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c107 : WindowCover.Covers (253573409171700267555806091828449178019646206451321901214517428224,158304802603277343891265166993795779858115993459624186314709072657,[1048573, 783421, 524221, 131071, 9343, 991, 127, 43, 23],1048573,4) :=
  WindowCover.node (WindowCover.add c105 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c108 : WindowCover.Covers (190180419619138548938317845387002675985048652199964890809742917632,118728790667028432768869269515901905684771607558506378161237196379,[786431, 783421, 524287, 524221, 131071, 9343, 991, 127, 43, 23],786431,5) :=
  WindowCover.node (WindowCover.add c101 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c109 : WindowCover.Covers (240859504955010235894239933547841032775331123717042239176704,150367708818727361128368209281622464618850433606651941410423,[780287, 524287, 524221, 391711, 131071, 9343, 991, 43, 23],780287,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c110 : WindowCover.Covers (215769973188863336321923273803274258527900798329850339262464,134704385743005018051380167637445035129162455665780608429303,[699007, 524287, 524221, 391711, 131071, 9343, 991, 23],699007,4) :=
  WindowCover.node (WindowCover.add c98 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c111 : WindowCover.Covers (174480901227251509466693495168514763900239869149353433104384,108927735956973760546730555797814462189439720314267942342263,[565247, 524287, 524221, 391711, 131071, 9343, 991, 127, 43],565247,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c112 : WindowCover.Covers (241826908898847642184343777194980209331574315643265903230976,150971656339880336315416444056632947689971030590740164313509,[783421, 524287, 524221, 131071, 9343, 991, 127, 43, 23],783421,4) :=
  WindowCover.node (WindowCover.add c106 (WindowCover.add c107 (WindowCover.add c108 (WindowCover.add c102 WindowCover.empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c113 : WindowCover.Covers (163101712016778584936256962874915974950224225509178209206272,101823740609244571875592672343447376058683598035573542502007,[528383, 524287, 524221, 391711, 131071, 9343, 991, 127, 23],528383,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c114 : WindowCover.Covers (308680262870901815604289612999099092611101444232183808,192708207132410716990502480858482154154625712855208329,[524287, 524221, 391711, 131071, 9343, 991, 127, 43, 23],524287,4) :=
  WindowCover.node (WindowCover.add c109 (WindowCover.add c110 (WindowCover.add c111 (WindowCover.add c112 (WindowCover.add c113 (WindowCover.add c99 WindowCover.empty)))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c115 : WindowCover.Covers (411600377681332214828685697668686660475716010258726912,256961063641107506283380802442948747053556526094491843,[699007, 524287, 391711, 262111, 131071, 9343, 991, 23],699007,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c116 : WindowCover.Covers (448155254659073676867124182079840850245121295916204032,279782212543536171504290292928248977547793048961853763,[761087, 524287, 391711, 262111, 131071, 9343, 127, 43, 23],761087,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c117 : WindowCover.Covers (311130994152818052153967141544834011068257771534155776,194238194595875731562819254366855536231252845718835267,[528383, 524287, 391711, 262111, 131071, 9343, 991, 127, 23],528383,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c118 : WindowCover.Covers (588835002863103447784125071055963108398925348864,367608712990152468120320400858573300487057391549,[524287, 391711, 262111, 131071, 9343, 991, 127, 43, 23],524287,4) :=
  WindowCover.node (WindowCover.add c115 (WindowCover.add c116 (WindowCover.add c117 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c119 : WindowCover.Covers (977437330318949354051342749570624049381376,610213431447303404879394478848715781312171,[340903, 262111, 131071, 12241, 9343, 127, 23],340903,4) :=
  WindowCover.node (WindowCover.add c92 (WindowCover.add c91 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c120 : WindowCover.Covers (751571388196810704124241347298502044024832,469205070489222152960874608194053210467539,[262127, 262111, 131071, 12241, 9343, 991, 23],262127,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c121 : WindowCover.Covers (1045630632434224890380506197215086192361472,652786586431397602295232762128528091977459,[364687, 262111, 131071, 12241, 9343, 127, 43],364687,4) :=
  WindowCover.node (WindowCover.add c97 (WindowCover.add c95 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c122 : WindowCover.Covers (1123113637663084884231805936920095650480128,701159313486987982002835090052916247183427,[391711, 262111, 131071, 9343, 991, 127, 43, 23],391711,4) :=
  WindowCover.node (WindowCover.add c118 (WindowCover.add c114 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c123 : WindowCover.Covers (1123182195448316424024519391073246675730432,701202114243216418839564740321088306577939,[391711, 262127, 131071, 9343, 8191, 991, 23],391711,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c124 : WindowCover.Covers (468138359050216992704210884025475739040396587230107069841408,292257538860321612419656819729584173210527666459067763517589,[783421, 729373, 524287, 131071, 9343, 8191, 127, 43],783421,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c125 : WindowCover.Covers (819272141390472279657158023719849049550525300736,511470784187766759660583821464610494159815875533,[524287, 391711, 364687, 131071, 9343, 8191, 127, 43],524287,4) :=
  WindowCover.node (WindowCover.add c124 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c126 : WindowCover.Covers (1533708112041456997865775733351120896,957492518163972221764590978680700109,[140207, 131071, 12241, 9343, 8191, 991, 43],140207,5) :=
  WindowCover.node (WindowCover.add c65 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c127 : WindowCover.Covers (2077147994260870894747349812097581056,1296763940435229291506222137045526269,[189887, 131071, 12241, 9343, 8191, 991, 127],189887,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c128 : WindowCover.Covers (2150394239255661463457475014015582208,1342491827784833505254007206216437621,[196583, 131071, 12241, 9343, 991, 127, 43, 23],196583,5) :=
  WindowCover.node (WindowCover.add c89 (WindowCover.add c90 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c129 : WindowCover.Covers (1606823091364213891721581714477154304,1003138455894670334770892562064566817,[146891, 131071, 9343, 8191, 991, 127, 43, 23],146891,5) :=
  WindowCover.node (WindowCover.add c74 (WindowCover.add c75 (WindowCover.add c76 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c130 : WindowCover.Covers (2867192319007548617943300018687442944,1789991380091414287581495260671556957,[262111, 131071, 12241, 9343, 991, 127, 43, 23],262111,4) :=
  WindowCover.node (WindowCover.add c119 (WindowCover.add c120 (WindowCover.add c121 (WindowCover.add c122 WindowCover.empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c131 : WindowCover.Covers (2133854764579418431813253194227646464,1332166175802664811827087997048812477,[195071, 131071, 12241, 9343, 8191, 991, 43, 23],195071,5) :=
  WindowCover.node (WindowCover.add c84 (WindowCover.add c85 (WindowCover.add c86 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c132 : WindowCover.Covers (1545784553868555084463144046212153344,965031883103333489981071671088807357,[141311, 131071, 12241, 9343, 8191, 991, 127, 43],141311,5) :=
  WindowCover.node (WindowCover.add c67 (WindowCover.add c68 (WindowCover.add c69 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c133 : WindowCover.Covers (3729082721580657711403303738747650048,2328072577828871756162062938406689461,[340903, 131071, 12241, 9343, 8191, 127, 23],340903,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c134 : WindowCover.Covers (2867367339903593517749058979743399936,1790100646249955755236806575054283149,[262127, 131071, 12241, 9343, 8191, 991, 23],262127,5) :=
  WindowCover.node (WindowCover.add c123 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c135 : WindowCover.Covers (7862266814516983461828328685568,4908426061884419228849723648579,[94207, 12241, 9343, 8191, 991, 127, 43],94207,4) :=
  WindowCover.node (WindowCover.add c30 (WindowCover.add c31 (WindowCover.add c32 (WindowCover.add c33 (WindowCover.add c34 (WindowCover.add c35 (WindowCover.add c36 WindowCover.empty))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c136 : WindowCover.Covers (8172724870626901711637276786688,5102247592664616449134001589419,[97927, 9343, 8191, 991, 127, 43, 23],97927,4) :=
  WindowCover.node (WindowCover.add c59 (WindowCover.add c60 (WindowCover.add c61 (WindowCover.add c62 (WindowCover.add c63 WindowCover.empty))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c137 : WindowCover.Covers (10938806002806237859935065997312,6829134908841728456957148920387,[131071, 12241, 9343, 8191, 991, 127, 43, 23],131071,4) :=
  WindowCover.node (WindowCover.add c126 (WindowCover.add c127 (WindowCover.add c128 (WindowCover.add c129 (WindowCover.add c130 (WindowCover.add c131 (WindowCover.add c132 (WindowCover.add c133 (WindowCover.add c134 (WindowCover.add c79 (WindowCover.add c80 (WindowCover.add c125 WindowCover.empty)))))))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c138 : WindowCover.Covers (5512132712351580796607904350208,3441217914903141346267662677059,[66047, 12241, 9343, 8191, 991, 127, 23],66047,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c139 : WindowCover.Covers (6153078376578508796213474623488,3841365591352580768790042942019,[73727, 12241, 9343, 8191, 991, 127, 43, 23],73727,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c140 : WindowCover.Covers (8845050166331606394556869771264,5521985832440226343384040054851,[105983, 12241, 9343, 8191, 991, 127, 43],105983,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c141 : WindowCover.Covers (11793400221775475192742493028352,7362665144107647686986989273667,[141311, 12241, 9343, 8191, 991, 127, 43],141311,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c142 : WindowCover.Covers (12259087305940352567455915180032,7653397440277943517413406184927,[146891, 9343, 8191, 991, 127, 43, 23],146891,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c143 : WindowCover.Covers (11701264282542854292799192301568,7305143915618040769999397110579,[140207, 12241, 9343, 8191, 991, 43],140207,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c144 : WindowCover.Covers (83456466696214583281975296,52102562037687424807601597,[12241, 9343, 8191, 991, 127, 43, 23],12241,4) :=
  WindowCover.node (WindowCover.add c135 (WindowCover.add c136 (WindowCover.add c137 (WindowCover.add c138 (WindowCover.add c139 (WindowCover.add c140 (WindowCover.add c141 (WindowCover.add c142 (WindowCover.add c143 (WindowCover.add c64 WindowCover.empty)))))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem close1 : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro p hp high residue far T allowed balance st mem inv
  have whole : WindowCover.Closed [(83456466696214583281975296,52102562037687424807601597,[12241, 9343, 8191, 991, 127, 43, 23],12241,4)] := (WindowCover.add c144 WindowCover.empty)
  exact whole st mem p hp high residue far T allowed balance inv
end WindowCover

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := WindowCover.close1
