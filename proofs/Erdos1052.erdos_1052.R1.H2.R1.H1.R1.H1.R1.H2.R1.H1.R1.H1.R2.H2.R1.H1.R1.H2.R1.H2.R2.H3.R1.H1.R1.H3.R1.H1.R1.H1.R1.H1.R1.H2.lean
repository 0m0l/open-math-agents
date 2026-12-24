import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib

open private WindowCover.Covers WindowCover.Closed WindowCover.add WindowCover.empty WindowCover.node
  from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1

namespace WindowCover

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c0 : WindowCover.Covers (457266574113222723505697637531648,285475960580418276566475365114447,[33023, 9343, 8191, 7933, 6121, 1471, 127],33023,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c1 : WindowCover.Covers (675265754795107975409576743796736,421579086382983317485307335206863,[48767, 9343, 8191, 7933, 6121, 1471, 43],48767,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c2 : WindowCover.Covers (9888344904848971572540716451988796986097664,6173247158195104499183109342238464916622923,[524287, 63463, 16381, 12241, 1471, 127, 73, 43],524287,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c3 : WindowCover.Covers (55545727838748886214461660547579710560862030560883681853033152512,34676925182669945161165517338861887728236361995218636673941765823,[50138623, 24100861, 131071, 16381, 7933, 127, 73, 43],50138623,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c4 : WindowCover.Covers (1107843083981500693247219160772735018832228633974551871488,691621012062296668202585406840189602499381803828530286401,[24100861, 131071, 97927, 16381, 7933, 127, 73, 43],24100861,4) :=
  WindowCover.node (WindowCover.add c3 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c5 : WindowCover.Covers (45966948567296086473887081747231074923055807463424,28696942074488403887420677910228584883311090165141,[12050431, 131071, 97927, 16381, 7933, 127, 73, 43],12050431,4) :=
  WindowCover.node (WindowCover.add c4 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c6 : WindowCover.Covers (32248736180455174195140359186364697022837249015808,20132728195401609976108764259968263316984286266773,[8454143, 131071, 97927, 16381, 7933, 1471, 127, 73],8454143,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c7 : WindowCover.Covers (3814547774494398746359224445001728977272832,2381403791655950221815358961868549339298411,[131071, 97927, 16381, 7933, 1471, 127, 73, 43],131071,4) :=
  WindowCover.node (WindowCover.add c5 (WindowCover.add c6 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c8 : WindowCover.Covers (103787543634742964804499997082784369921240353489324213698585216155648,64794073026500900836077267290683400548847124490374573281369701376759,[8123383, 4194271, 524287, 146891, 16381, 1471, 127, 73, 43],8123383,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c9 : WindowCover.Covers (12776392650494297057051592917777168963235069706088523415683072,7976242536699414620248394947115432148016057409871548993980673,[4194271, 1015423, 524287, 146891, 16381, 1471, 127, 73, 43],4194271,5) :=
  WindowCover.node (WindowCover.add c8 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c10 : WindowCover.Covers (3145598724807870123394893673812388448002283306930405376,1963783189957849264928995278492644307148418075226254813,[1048573, 146891, 131071, 16381, 7933, 1471, 127, 73, 43],1048573,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c11 : WindowCover.Covers (2046633792956407175120387755403449131857343171539238912,1277703652647238875078190027602261525116530086496728797,[682237, 524287, 146891, 131071, 16381, 1471, 127, 73],682237,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c12 : WindowCover.Covers (3046152622074652539714065496414435917183022394849099776,1901699374384586646940170281585389248338044301350949663,[1015423, 524287, 146891, 131071, 16381, 1471, 127, 73, 43],1015423,5) :=
  WindowCover.node (WindowCover.add c9 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c13 : WindowCover.Covers (2284614466555989404785549122310826937887266796136824832,1426274062584702630283423421407768125883557280509638527,[761567, 524287, 146891, 131071, 16381, 1471, 127, 73, 43],761567,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c14 : WindowCover.Covers (2999882435391178994896777598731599723054627815424,1872814949419686817159125095241479903782014294881,[524287, 146891, 131071, 16381, 7933, 1471, 127, 73, 43],524287,5) :=
  WindowCover.node (WindowCover.add c10 (WindowCover.add c11 (WindowCover.add c12 (WindowCover.add c13 WindowCover.empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c15 : WindowCover.Covers (8736780008147830724523584711249632846029983129354764044730368,5454329168918058765423247009225002613858893217305247290765271,[4194271, 682237, 524287, 149503, 16381, 12241, 1471, 127],4194271,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c16 : WindowCover.Covers (117524063315882656848426630652078142105359012087185251717657590235136,73369704934099651582040203936013219390089262991692364025665122237891,[12050431, 4194271, 761567, 524287, 149503, 16381, 12241, 127, 43],12050431,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c17 : WindowCover.Covers (9752684660258043599468187584650752944405562563000666840629248,6088554420509909693855780256823446347279135741426374212313661,[4194271, 761567, 524287, 149503, 16381, 12241, 1471, 127, 43],4194271,5) :=
  WindowCover.node (WindowCover.add c16 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c18 : WindowCover.Covers (58537721145525487813743304959381853092820417105608804033471795167232,36544813883688548796810469748599416867238203405565879603167779027203,[12050431, 1566847, 1015423, 524287, 149503, 131071, 16381, 127, 43],12050431,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c19 : WindowCover.Covers (39461190051113803994608437574201754369019126549905336916107260329984,24635427549514165475963525634708565759119825547759741684626872042779,[8123383, 1566847, 524287, 149503, 131071, 16381, 1471, 127, 43],8123383,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c20 : WindowCover.Covers (4857728017180254435172390911743400825200326187941544671051776,3032656166712090944864168737914802953291729018287053766223613,[1566847, 1015423, 524287, 149503, 131071, 16381, 1471, 127, 43],1566847,4) :=
  WindowCover.node (WindowCover.add c18 (WindowCover.add c19 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c21 : WindowCover.Covers (9752740465993066552926233995685142611568461329103941024088064,6088590774597472145760918421774488422310417736470101458878059,[3145721, 1015423, 149503, 131071, 16381, 12241, 1471, 127, 43],3145721,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c22 : WindowCover.Covers (31559838871291335058337881211381332603352930008675034701755410546688,19702652639682758803833418320597555137417640539426075993825597509931,[6291437, 1566847, 149503, 131071, 16381, 7933, 1471, 127, 43],6291437,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c23 : WindowCover.Covers (60448770575097932350238001322086997377402027178889455124749517586432,37737873899311865771720696395195043191586722636363792304421356969353,[12050431, 1566847, 1048573, 149503, 131071, 16381, 7933, 127, 43],12050431,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c24 : WindowCover.Covers (5016315645372542025898988627302904773654755877539448803557376,3131661755443590836852283241586549326873596690140277331526263,[1566847, 1048573, 149503, 131071, 16381, 7933, 1471, 127, 43],1566847,4) :=
  WindowCover.node (WindowCover.add c22 (WindowCover.add c23 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c25 : WindowCover.Covers (3100318612386303224800613021648175716598116848565747712,1935515188599838366390699754293050280781549837531714179,[1015423, 524287, 149503, 131071, 16381, 12241, 1471, 127, 43],1015423,4) :=
  WindowCover.node (WindowCover.add c20 (WindowCover.add c21 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c26 : WindowCover.Covers (2401154362095228414619307500946223572769296598712713216,1499029611586264528496010429612523869722583613213314563,[786431, 524287, 149503, 131071, 16381, 12241, 7933, 1471, 127, 43],786431,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c27 : WindowCover.Covers (2134229162012051167356126019314343575991720170177429504,1332389226398857635660866321866967950911362857925742211,[699007, 524287, 149503, 131071, 16381, 12241, 7933, 1471],699007,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c28 : WindowCover.Covers (2325238959289727418600459766236131787448587636424310784,1451635914920592802385868785498945191495527051405685091,[761567, 524287, 149503, 131071, 16381, 12241, 1471, 127, 43],761567,5) :=
  WindowCover.node (WindowCover.add c17 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c29 : WindowCover.Covers (3053225659809402993036025366396870387737651314688,1906117143889628624120883370076362541306972402173,[524287, 149503, 131071, 16381, 12241, 7933, 1471, 127, 43],524287,4) :=
  WindowCover.node (WindowCover.add c25 (WindowCover.add c26 (WindowCover.add c27 (WindowCover.add c28 (WindowCover.add c24 (WindowCover.add c15 WindowCover.empty)))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c30 : WindowCover.Covers (2281160601912042360702757965702153956072789901312,1424118951166346520098753823337183732226615320669,[391711, 149503, 131071, 16381, 7933, 1471, 127, 43],391711,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c31 : WindowCover.Covers (2331813163726379572488929367922620542311192455599357952,1455741548445993589788843146990468965040852146327345193,[783421, 195071, 131071, 16381, 7933, 1471, 73, 43],783421,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c32 : WindowCover.Covers (3983832110915693631324402960949341156602894352384,2487095090905826273291404452647546318771478923261,[524287, 195071, 131071, 16381, 12241, 7933, 1471, 73, 43],524287,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c33 : WindowCover.Covers (1848251958400669369400051603829036667294110947015472653008896,1153856040980572047325185135675744162806043385777831296835031,[783421, 524287, 294911, 131071, 16381, 7933, 1471, 127, 73, 43],783421,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c34 : WindowCover.Covers (2463884711145944412446471787298457816320380161381873171300352,1538194321402813175505712773667204978444535181172807828570703,[783421, 524287, 393143, 131071, 7933, 1471, 127, 73, 43],783421,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c35 : WindowCover.Covers (3311451425467865953508425790193690695568615446736055169974272,2067328504197665058549268415026081522818564320447347959606743,[783421, 528383, 524287, 131071, 16381, 7933, 1471, 127, 73],783421,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c36 : WindowCover.Covers (4226906348644620592105437159275193568177323902999986176,2638847444985091104973275435590929427240990885420926883,[528383, 524287, 391711, 131071, 16381, 7933, 1471, 127, 73],528383,5) :=
  WindowCover.node (WindowCover.add c35 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c37 : WindowCover.Covers (4821315053922770362870264259798267663702260076859359232,3009936069244713782962412591718489208993459429545769187,[602687, 524287, 391711, 131071, 16381, 7933, 1471, 127],602687,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c38 : WindowCover.Covers (5154182008953775584144010702153525968972401579258806272,3217744500223434977395121423900710388455133311450305797,[644297, 524287, 391711, 131071, 16381, 7933, 127, 43],644297,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c39 : WindowCover.Covers (5998666281023303602954603740823038948163801055232,3744957604987130492038182339941341806109363872389,[393143, 391711, 131071, 7933, 1471, 127, 73, 43],393143,5) :=
  WindowCover.node (WindowCover.add c34 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c40 : WindowCover.Covers (10210560606084753641304333646346430166597632,6374444552527895920367157153774926554089011,[262127, 131071, 16381, 12241, 7933, 1471, 73],262127,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c41 : WindowCover.Covers (15258191097977594985436897780006915909091328,9525688121083500131092712676917411237410723,[391711, 131071, 16381, 7933, 1471, 127, 73, 43],391711,4) :=
  WindowCover.node (WindowCover.add c39 (WindowCover.add c36 (WindowCover.add c37 (WindowCover.add c38 WindowCover.empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c42 : WindowCover.Covers (5823565787905508028099108441156140113330176,3635636862805350169126610749601578031320579,[149503, 131071, 16381, 12241, 7933, 1471, 127, 43],149503,4) :=
  WindowCover.node (WindowCover.add c29 (WindowCover.add c30 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c43 : WindowCover.Covers (7416258678636728679405537338991597739573248,4629957512199577426875611507644622803295963,[190391, 131071, 16381, 12241, 1471, 127, 73, 43],190391,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c44 : WindowCover.Covers (5721821661741598119538836667502593465909248,3572117846560541873361584581043359655650463,[146891, 131071, 16381, 7933, 1471, 127, 73, 43],146891,5) :=
  WindowCover.node (WindowCover.add c14 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c45 : WindowCover.Covers (29102689929919424029229922828687507456,18168807681759887555716817311751259541,[97927, 16381, 7933, 1471, 127, 73, 43],97927,4) :=
  WindowCover.node (WindowCover.add c7 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c46 : WindowCover.Covers (29851595029823403979332645293440106496,18636353867776358157699992326053884701,[100447, 16381, 12241, 7933, 1471, 127],100447,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c47 : WindowCover.Covers (38952575101037484134866682103195500544,24318153233081277092276481071293405693,[131071, 16381, 12241, 7933, 1471, 127, 73, 43],131071,4) :=
  WindowCover.node (WindowCover.add c40 (WindowCover.add c41 (WindowCover.add c42 (WindowCover.add c43 (WindowCover.add c44 (WindowCover.add c32 (WindowCover.add c31 (WindowCover.add c33 WindowCover.empty)))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c48 : WindowCover.Covers (22041584702253327356832825303877287936,13760515070747450451304024319755079461,[74167, 16381, 12241, 7933, 1471, 43],74167,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c49 : WindowCover.Covers (20983607656357228697163899917163298816,13100013315898785632629380251930735981,[70607, 16381, 12241, 7933, 127, 73, 43],70607,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c50 : WindowCover.Covers (44430280974620880341332309273957367808,27737919622230319209639132604478321149,[149503, 16381, 12241, 7933, 1471, 127, 43],149503,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c51 : WindowCover.Covers (19628446047007169739835164028563357696,12253977360249934067136015940335509501,[66047, 16381, 12241, 7933, 1471, 127, 73],66047,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c52 : WindowCover.Covers (38950197624529852452485403619180412928,24316668959474875598301931309343238629,[131063, 16381, 12241, 7933, 1471, 73],131063,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c53 : WindowCover.Covers (4596497551961930940053564651246457582715462340925456384,2869571194375052490496111949026634281056417167398675291,[1566847, 1048447, 131071, 63463, 18541, 1471, 43],1566847,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c54 : WindowCover.Covers (2933595059611354094368799431244420379459566174208,1831430378572414850011591399177222971391857129253,[1048447, 131071, 63463, 18541, 12241, 1471, 43],1048447,4) :=
  WindowCover.node (WindowCover.add c53 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c55 : WindowCover.Covers (5595388526175220669496153700341072806281216,3493192884321047076436387769275979518428859,[262111, 63463, 18541, 12241, 1471, 43],262111,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c56 : WindowCover.Covers (8128589504562737211914778467633961898082304,5074672588762453092866069816305304443876013,[380777, 18541, 12241, 8191, 1471, 43],380777,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c57 : WindowCover.Covers (8362001092529712637688001153201693593174016,5220391658153536751063381122848194898891259,[391711, 63463, 18541, 8191, 1471, 43],391711,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c58 : WindowCover.Covers (1632110866982282113037588371213920390594435219456,1018920224996813483360950660291202677914866152157,[524287, 131071, 70607, 18541, 12241, 8191, 7933, 43],524287,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c59 : WindowCover.Covers (6225248850626811752045008516224670186340352,3886419960973420275214597974020596030091651,[262111, 70607, 18541, 12241, 7933, 43],262111,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c60 : WindowCover.Covers (6707760737336822387019929134188061406527488,4187653056597549008122639881610137975860207,[282427, 18541, 12241, 8191, 7933, 43],282427,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c61 : WindowCover.Covers (3250560710817236320897219361856412232712192,2029317015261865702053319895724789588794771,[131071, 73727, 18541, 12241, 8191, 7933, 1471, 43],131071,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c62 : WindowCover.Covers (20527238763470976569653748756362536395516145433589862084257782164885602304,12815056775625955040128915045122200498641257748909631954484751921190970733,[8123383, 4194271, 524287, 262111, 97927, 18541, 1471, 43],8123383,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c63 : WindowCover.Covers (2526931973604962731006406782735192180440583066563129612518352224256,1577551714061242100751486793756025106613988008310039296988059275451,[4194271, 1015423, 524287, 262111, 97927, 18541, 1471, 43],4194271,4) :=
  WindowCover.node (WindowCover.add c62 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c64 : WindowCover.Covers (622140709924133630165206597331512603763822262155771482472448,388399615872839919592877149276020807691460148577878480267631,[1048573, 262111, 131071, 97927, 18541, 7933, 1471, 43],1048573,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c65 : WindowCover.Covers (602472127130754212174700825968175688281681079949781419163648,376120597372282835503830533066658093054547025766823196924581,[1015423, 524287, 262111, 131071, 97927, 18541, 1471, 43],1015423,4) :=
  WindowCover.node (WindowCover.add c63 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c66 : WindowCover.Covers (466606422424222094995759722015438223724019734679371869323264,291300174914377321183499832040583077967487906045882881893157,[786431, 524287, 262111, 131071, 97927, 18541, 7933, 1471, 43],786431,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c67 : WindowCover.Covers (451854095348065659131025619476131766211260809962336064372736,282090355427262650330104505783280075351131710402622593354949,[761567, 524287, 262111, 131071, 97927, 18541, 1471, 43],761567,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c68 : WindowCover.Covers (593246057726769152899862463514187296864724760121049088,370361169026996987873281889993600567291860443984498001,[524221, 131071, 97927, 18541, 7933, 1471, 43],524221,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c69 : WindowCover.Covers (1196058135706393526718639601502878756274324560637067264,746695802467422485242294037660877620768287398425869691,[528383, 524287, 131071, 97927, 18541, 8191, 7933, 1471],528383,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c70 : WindowCover.Covers (1544324412525849584547358066198297066003290484950171648,964117892112287704305867064935178015492727982996936049,[682237, 524287, 131071, 97927, 18541, 8191, 1471],682237,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c71 : WindowCover.Covers (1131669517354802264879883834547552939145485615104,706498154455843981590363396341620361053564134181,[262111, 131071, 97927, 18541, 7933, 1471, 43],262111,4) :=
  WindowCover.node (WindowCover.add c68 (WindowCover.add c64 (WindowCover.add c65 (WindowCover.add c66 (WindowCover.add c67 WindowCover.empty))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c72 : WindowCover.Covers (848752138016101698659912875910664704359114211328,529872941987910379316314109453722870985928855293,[196583, 131071, 97927, 18541, 7933, 1471, 43],196583,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c73 : WindowCover.Covers (2263615354943362264411185050082664797333614493696,1413171510944565751059920621331264671210632057477,[524287, 131071, 97927, 18541, 8191, 7933, 1471, 43],524287,4) :=
  WindowCover.node (WindowCover.add c69 (WindowCover.add c70 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c74 : WindowCover.Covers (1697504276032203397319825751821329408718228422656,1059750838953234330672746736365016353564584733873,[262111, 146891, 131071, 18541, 7933, 1471, 43],262111,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c75 : WindowCover.Covers (22216496557417100556465853462191538176,13869787817373422107244299587922634861,[66047, 18541, 12241, 8191, 7933, 1471],66047,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c76 : WindowCover.Covers (21347319184834042964443267383183802368,13327151032658099341257664765217711269,[63463, 18541, 12241, 8191, 1471, 43],63463,4) :=
  WindowCover.node (WindowCover.add c55 (WindowCover.add c56 (WindowCover.add c57 (WindowCover.add c54 WindowCover.empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c77 : WindowCover.Covers (44088551307742463119808205320318091264,27524746907671079822226862556794520173,[131071, 18541, 12241, 8191, 7933, 1471, 43],131071,4) :=
  WindowCover.node (WindowCover.add c74 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c78 : WindowCover.Covers (23750338979622496307093946542793424896,14827382143341638753103066922107794141,[70607, 18541, 12241, 8191, 7933, 43],70607,5) :=
  WindowCover.node (WindowCover.add c59 (WindowCover.add c60 (WindowCover.add c58 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c79 : WindowCover.Covers (222522443852352284040677135163326280237083639188291584,138919870877433610487344415102358253452352303980909791,[524287, 149503, 131071, 48767, 24481, 8191, 7933, 1471, 43],524287,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c80 : WindowCover.Covers (390079599601163278619087647242205345883654636791922688,243525832178450145777154616619727739017291676700568061,[524221, 131071, 48767, 24481, 7933, 1471, 73, 43],524221,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c81 : WindowCover.Covers (166887978969088601294316923018457690105817113237147329982185277443014656,104187370811532481041868632211222941299523139441850808250643439590797099,[4194271, 524287, 524221, 149503, 63463, 24481, 1471, 127, 43],4194271,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c82 : WindowCover.Covers (75902000268441475549568607995990637893755096686586635485184,47385359130673345365545686486440997981051328859665393532889,[524287, 262111, 149503, 131071, 63463, 24481, 1471, 127, 43],524287,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c83 : WindowCover.Covers (144771576439745856379639831535321498668203538296864768,90380572340480205241681915604317860219786736767582247,[262111, 149503, 131071, 63463, 24481, 1471, 127, 43],262111,4) :=
  WindowCover.node (WindowCover.add c82 (WindowCover.add c81 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c84 : WindowCover.Covers (210314031152993940378641556938853046101976280771592192,131298736772172976759128440920317506174520467535317729,[380777, 149503, 131071, 24481, 8191, 1471, 127, 43],380777,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c85 : WindowCover.Covers (108578682329809392284729873651491124001152653722648576,67785343050877758609999412520816058523245251340010991,[196583, 149503, 131071, 63463, 24481, 1471, 127, 43],196583,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c86 : WindowCover.Covers (552327159533885729686698173053204350309041700864,344817929581285048096729689346566379204942702777,[149503, 131071, 63463, 24481, 8191, 1471, 127, 43],149503,4) :=
  WindowCover.node (WindowCover.add c83 (WindowCover.add c84 (WindowCover.add c85 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c87 : WindowCover.Covers (2831228716368327900949480705414746649657344,1767544229010880093146592261801354281245863,[100447, 63463, 24481, 8191, 1471, 127],100447,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c88 : WindowCover.Covers (2090500273132428159422000288300423398293504,1305100728075999719935919522544436797287743,[74167, 63463, 24481, 8191, 1471, 43],74167,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c89 : WindowCover.Covers (1990158063926956200524061540776565301837824,1242456174676906336045889273238705205092503,[70607, 63463, 24481, 8191, 127, 73, 43],70607,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c90 : WindowCover.Covers (3694397203645960841761412223440204611977216,2306428162520384528047796294031333011410759,[131071, 63463, 24481, 8191, 1471, 127, 73, 43],131071,4) :=
  WindowCover.node (WindowCover.add c86 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c91 : WindowCover.Covers (161068187779805487004500334442297686530387549351837696,100554670772643679805547090668169975521776186485805583,[262111, 149503, 131071, 70607, 24481, 7933, 127, 43],262111,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c92 : WindowCover.Covers (4110267202745399015427483207372147473252352,2566061693759777986730390194801227958600751,[131071, 70607, 24481, 8191, 7933, 127, 73, 43],131071,5) :=
  WindowCover.node (WindowCover.add c91 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c93 : WindowCover.Covers (2325823195596471818361095997042674513215488,1452015301943843061713367942396278917575527,[74167, 70607, 24481, 8191, 7933, 43],74167,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c94 : WindowCover.Covers (21659137811352558769647858572052135936,13521932427465862406269392959095747361,[48767, 24481, 8191, 7933, 1471, 73, 43],48767,5) :=
  WindowCover.node (WindowCover.add c79 (WindowCover.add c80 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c95 : WindowCover.Covers (28186013821761786207286165034791600128,17596784662666680867986025085879660729,[63463, 24481, 8191, 1471, 127, 73, 43],63463,4) :=
  WindowCover.node (WindowCover.add c87 (WindowCover.add c88 (WindowCover.add c89 (WindowCover.add c90 WindowCover.empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c96 : WindowCover.Covers (14666817730522205151100124702334517248,9156494649090679644887611780265730209,[33023, 24481, 8191, 7933, 1471, 127, 73],33023,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c97 : WindowCover.Covers (29333635461044410302200249404669034496,18313266574463014217542079618787229601,[66047, 24481, 8191, 7933, 1471, 127, 73],66047,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c98 : WindowCover.Covers (12449740631722336930584989572911857664,7772331451069280232742168967465968673,[28031, 24481, 8191, 7933, 1471, 127, 43],28031,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c99 : WindowCover.Covers (2911960636773774204137092344996369291804672,1817942858371254983457153595263473283558761,[131071, 48767, 25111, 12241, 8191, 7933, 1471],131071,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c100 : WindowCover.Covers (293664495831978757642617835708126664795319435264,183333569670895582570703568488436264906879066061,[131071, 97927, 50221, 8191, 7933, 1471, 127],131071,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c101 : WindowCover.Covers (85927252078734858533432484549599604135653797279439332469069313378091008,53643988347526498157767146016159473386245329629160843108441510698908063,[1015423, 524287, 524221, 391711, 131071, 50221, 1471, 127],1015423,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c102 : WindowCover.Covers (161403735556486729709390410536341306481263483063983757328384,100763901338978252617118378620744235979804544138235369048863,[524221, 391711, 131071, 50221, 7933, 1471, 127],524221,4) :=
  WindowCover.node (WindowCover.add c101 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c103 : WindowCover.Covers (307891953326046464492887384612513985451323071263670272,192216453249637562434771553640056838584880316008392203,[391711, 262111, 131071, 50221, 7933, 1471, 127],391711,4) :=
  WindowCover.node (WindowCover.add c102 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c104 : WindowCover.Covers (440496743747968136463926753562189997192979152896,275001290578977432366897973784910100262811817913,[146891, 131071, 50221, 8191, 7933, 1471, 127],146891,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c105 : WindowCover.Covers (584977948400209952320692207001630634292056948736,365201249596855537161862569144441784509377457653,[195071, 131071, 50221, 12241, 8191, 7933, 1471],195071,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c106 : WindowCover.Covers (786016137688011765003082327354061109823858016256,490709868371420670940493255589086950800157044373,[262111, 131071, 50221, 12241, 7933, 1471, 127],262111,4) :=
  WindowCover.node (WindowCover.add c103 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c107 : WindowCover.Covers (2998779673147401740489112773753437880844288,1872145268117021685242104511405804986437643,[131071, 50221, 12241, 8191, 7933, 1471, 127],131071,4) :=
  WindowCover.node (WindowCover.add c104 (WindowCover.add c105 (WindowCover.add c106 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c108 : WindowCover.Covers (2240482298522787152424757657685292547571712,1398734805341346160254393179943971320176691,[97927, 50221, 8191, 7933, 1471, 127],97927,4) :=
  WindowCover.node (WindowCover.add c100 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c109 : WindowCover.Covers (2831228716368327900949480705414746649657344,1767545587530671459513441675370547219138873,[97927, 63463, 25111, 8191, 1471, 127],97927,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c110 : WindowCover.Covers (28911329919617758975466472361477275648,18049624593122136484457214816858958399,[63463, 25111, 12241, 8191, 1471, 127],63463,4) :=
  WindowCover.node (WindowCover.add c109 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c111 : WindowCover.Covers (32165813421221018620631171695751725056,20081462326813650327877197210563012711,[70607, 25111, 12241, 8191, 7933, 127],70607,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c112 : WindowCover.Covers (1154045494172861880898490359463400161205685321728,720467484807649350917098721206235918119008930943,[524287, 131071, 33023, 28031, 12241, 8191, 7933, 1471, 127],524287,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c113 : WindowCover.Covers (3160441357806505563850583113021112539152384,1973082329022032244101042714440357178116433,[97927, 63463, 28031, 8191, 1471, 127, 43],97927,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c114 : WindowCover.Covers (32273112468410521647032341240718819328,20148501731106152992545903728699512679,[63463, 28031, 12241, 8191, 1471, 127, 43],63463,5) :=
  WindowCover.node (WindowCover.add c113 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c115 : WindowCover.Covers (16793572200882217743470251435987304448,10484281749465333978425907675855916159,[33023, 28031, 12241, 8191, 7933, 1471, 127],33023,6) :=
  WindowCover.node (WindowCover.add c112 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c116 : WindowCover.Covers (2819895475039837739431097848249047557603328,1760481244363128089189325207017071866215969,[74167, 63463, 33023, 12241, 8191, 1471],74167,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c117 : WindowCover.Covers (38020379072374039200613443105504362496,23736719084810334639250949977983090407,[63463, 33023, 12241, 8191, 1471, 127, 73],63463,5) :=
  WindowCover.node (WindowCover.add c116 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c118 : WindowCover.Covers (444126021394204371096781876887552,277276281654927766856058255769183,[24481, 8191, 7933, 1471, 127, 73, 43],24481,4) :=
  WindowCover.node (WindowCover.add c94 (WindowCover.add c95 (WindowCover.add c96 (WindowCover.add c97 (WindowCover.add c98 (WindowCover.add c92 (WindowCover.add c93 WindowCover.empty))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c119 : WindowCover.Covers (455554801456223354586324094943232,284411776832518735081184545591273,[25111, 12241, 8191, 7933, 1471, 127],25111,4) :=
  WindowCover.node (WindowCover.add c110 (WindowCover.add c111 (WindowCover.add c107 (WindowCover.add c108 (WindowCover.add c99 WindowCover.empty))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c120 : WindowCover.Covers (297184563453960297659810501885952,185534200800186746818720243770883,[16381, 12241, 7933, 1471, 127, 73, 43],16381,4) :=
  WindowCover.node (WindowCover.add c45 (WindowCover.add c46 (WindowCover.add c47 (WindowCover.add c48 (WindowCover.add c49 (WindowCover.add c50 (WindowCover.add c51 (WindowCover.add c52 (WindowCover.add c2 WindowCover.empty))))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c121 : WindowCover.Covers (336368952238025383909669535219712,209998755694784352162010380303763,[18541, 12241, 8191, 7933, 1471, 43],18541,4) :=
  WindowCover.node (WindowCover.add c75 (WindowCover.add c76 (WindowCover.add c77 (WindowCover.add c78 (WindowCover.add c71 (WindowCover.add c72 (WindowCover.add c73 (WindowCover.add c61 WindowCover.empty)))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c122 : WindowCover.Covers (508526289997644674887059454820352,317484230671511794156373063496833,[28031, 12241, 8191, 7933, 1471, 127, 43],28031,5) :=
  WindowCover.node (WindowCover.add c114 (WindowCover.add c115 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c123 : WindowCover.Covers (599085766298595096442289220747264,374024535316804037616421379039489,[33023, 12241, 8191, 7933, 1471, 127, 73],33023,5) :=
  WindowCover.node (WindowCover.add c117 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c124 : WindowCover.Covers (331761158371751063582139815559168,207121905258104818941086447581841,[18287, 12241, 8191, 7933, 1471, 73, 43],18287,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c125 : WindowCover.Covers (24275817958990385366754656256,15156784641792888393000591763,[16381, 7933, 6121, 1471, 127, 73, 43],16381,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c126 : WindowCover.Covers (18140920733363465856416219136,11326182821572965436708396543,[12241, 8191, 7933, 1471, 127, 73, 43],12241,4) :=
  WindowCover.node (WindowCover.add c118 (WindowCover.add c119 (WindowCover.add c120 (WindowCover.add c121 (WindowCover.add c122 (WindowCover.add c123 (WindowCover.add c124 WindowCover.empty))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c127 : WindowCover.Covers (180891019683009921024,112961316096903899953,[7933, 6121, 1471, 127, 73, 43],7933,4) :=
  WindowCover.node (WindowCover.add c125 (WindowCover.add c126 (WindowCover.add c0 (WindowCover.add c1 WindowCover.empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c128 : WindowCover.Covers (2237235760213762095997741684981587479887872,1396707692847502100231611943137322729190401,[131071, 48767, 16381, 12241, 9343, 3967, 1471, 43],131071,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c129 : WindowCover.Covers (69370454211158748570832258991824276844822828520322169989367455908102144,43307661996912143554789132943303159793131931110642750286496038959518343,[1048573, 783421, 131071, 126943, 70607, 16381, 9343, 127, 43],1048573,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c130 : WindowCover.Covers (66156946682979692964761913791324481481347838607787499966018093056,41301523114663589044147744547402193069182528169848689873281153491,[783421, 524287, 131071, 126943, 70607, 16381, 9343, 127, 43],783421,5) :=
  WindowCover.node (WindowCover.add c129 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c131 : WindowCover.Covers (116131663411575096202585114716601102369609036200935424,72500702556849608934697584717074215402116605876845781,[282427, 131071, 126943, 16381, 12241, 9343, 127, 43],282427,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c132 : WindowCover.Covers (2420068595218356247126445117006045949984768,1510856028266908914203986443982561743006377,[97927, 70607, 16381, 9343, 3967, 127, 43],97927,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c133 : WindowCover.Covers (3137133279056031119140791693215581826187264,1958526216429444568870655193751246697462993,[126943, 70607, 16381, 12241, 9343, 127, 43],126943,5) :=
  WindowCover.node (WindowCover.add c131 (WindowCover.add c130 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c134 : WindowCover.Covers (23116738071998360732167856400667508736,14431981655970645908137123021625446271,[66047, 16381, 12241, 9343, 3967, 1471, 127],66047,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c135 : WindowCover.Covers (17068754274091812866193707923748683776,10656115333273585310492877472036703231,[48767, 16381, 12241, 9343, 3967, 1471, 43],48767,5) :=
  WindowCover.node (WindowCover.add c128 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c136 : WindowCover.Covers (427717612858507942631767118569153866763648106496,267023005926932271717199804956812562310550660333,[262111, 131071, 24481, 23801, 9343, 1471, 127, 43],262111,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c137 : WindowCover.Covers (1185265107102493365139413347299500497043456,739958654855477508804848407712729508523079,[95203, 24481, 9343, 8191, 1471, 127, 43],95203,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c138 : WindowCover.Covers (16793572200882217743470251435987304448,10484414706630289655645884772577067219,[33023, 23801, 12241, 9343, 8191, 1471, 127],33023,6) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c139 : WindowCover.Covers (523054391720121709544785714348032,326558968801461001605464803183093,[24481, 9343, 8191, 3967, 1471, 127, 43],24481,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c140 : WindowCover.Covers (349999062378851149651281740562432,218510782563487303104412358193793,[16381, 12241, 9343, 3967, 1471, 127, 43],16381,4) :=
  WindowCover.node (WindowCover.add c134 (WindowCover.add c135 (WindowCover.add c132 (WindowCover.add c133 WindowCover.empty)))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c141 : WindowCover.Covers (130814962062968012498765134511247865818064144209707465143542224717532943613952,81667142441414467837917336177823672114096656862590525602131294403490162908999,[12050431, 2113471, 1048573, 131071, 126943, 24481, 18541, 16381],12050431,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c142 : WindowCover.Covers (5136393701133647250643945667568968056674116596358049359292530688,3206627305447821746523990587378624898829126774685529347959364999,[1048573, 131071, 126943, 33023, 24481, 18541, 16381, 1471],1048573,5) :=
  WindowCover.node (WindowCover.add c141 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c143 : WindowCover.Covers (17003468511487457787685317276579397632,10615704754149091339440539899819136371,[24481, 18541, 16381, 3967, 1471, 43],24481,4) :=
  WindowCover.node (WindowCover.add c142 WindowCover.empty) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c144 : WindowCover.Covers (891553690361880892979431505657856,556649377693841517840963131474951,[23801, 16381, 12241, 1471, 127, 73, 43],23801,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c145 : WindowCover.Covers (186773283746309210112,116635086367041452731,[8191, 6121, 3967, 1471, 127, 73, 43],8191,4) :=
  WindowCover.node (WindowCover.add c139 (WindowCover.add c140 (WindowCover.add c138 (WindowCover.add c137 (WindowCover.add c136 (WindowCover.add c144 (WindowCover.add c143 WindowCover.empty))))))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c146 : WindowCover.Covers (700040854468650761169203852476416,437043113857256466887929246808489,[48767, 12241, 8191, 6277, 3967, 1471],48767,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c147 : WindowCover.Covers (351427169436956773600402901827584,219395338453041925192925459657527,[24481, 8191, 6277, 3967, 1471, 127],24481,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c148 : WindowCover.Covers (1013543402483646918976278412394496,632770175325923418655156567543769,[70607, 12241, 8191, 6277, 3967, 127],70607,5) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c149 : WindowCover.Covers (14354512271748908324499750912,8961861788858376912418833367,[12241, 8191, 6277, 3967, 1471, 127],12241,4) :=
  WindowCover.node (WindowCover.add c146 (WindowCover.add c147 (WindowCover.add c148 WindowCover.empty))) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c150 : WindowCover.Covers (1135633821569936284188672,709058181140265780004981,[7933, 6277, 6121, 1471, 127],7933,4) :=
  WindowCover.node WindowCover.empty (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem c151 : WindowCover.Covers (143135092206949367808,89380837153695421657,[6277, 6121, 3967, 1471, 127],6277,4) :=
  WindowCover.node (WindowCover.add c150 (WindowCover.add c149 WindowCover.empty)) (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem close2 : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro p hp high residue far T allowed balance st mem inv
  have whole : WindowCover.Closed [(180891019683009921024,112961316096903899953,[7933, 6121, 1471, 127, 73, 43],7933,4),
    (186773283746309210112,116635086367041452731,[8191, 6121, 3967, 1471, 127, 73, 43],8191,4),
    (143135092206949367808,89380837153695421657,[6277, 6121, 3967, 1471, 127],6277,4)] := (WindowCover.add c127 (WindowCover.add c145 (WindowCover.add c151 WindowCover.empty)))
  exact whole st mem p hp high residue far T allowed balance inv
end WindowCover

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := WindowCover.close2
