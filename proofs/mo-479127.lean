import OMAStatements.S_mo_479127
open OMA.S_mo_479127

namespace OMA.S_mo_479127.Pf

def mulN (g h : Nat) : Nat :=
  let a := g % 3
  let b := g / 3 % 3
  let si := g / 9 % 2
  let k := g / 18
  let a2 := h % 3
  let b2 := h / 3 % 3
  let si2 := h / 9 % 2
  let k2 := h / 18
  let s := si + 1
  let x := (s * a2) % 3
  let y := (s * (b2 + k * a2)) % 3
  ((a + x) % 3) + 3 * ((b + y) % 3) + 9 * ((si + si2) % 2) + 18 * ((k + k2) % 3)

def invN (g : Nat) : Nat :=
  let a := g % 3
  let b := g / 3 % 3
  let si := g / 9 % 2
  let k := g / 18
  let s := si + 1
  let k' := (3 - k) % 3
  let a' := (3 - (s * a) % 3) % 3
  let b' := (3 - (s * (b + k' * a)) % 3) % 3
  a' + 3 * b' + 9 * si + 18 * k'

def mulC (x y : Fin 54) : Fin 54 := ⟨mulN x.val y.val % 54, Nat.mod_lt _ (by norm_num)⟩
def invC (x : Fin 54) : Fin 54 := ⟨invN x.val % 54, Nat.mod_lt _ (by norm_num)⟩
def cmC (x y : Fin 54) : Fin 54 := mulC (mulC (mulC x y) (invC x)) (invC y)

def decG (e : Fin 54) : G :=
  SemidirectProduct.mk (Multiplicative.ofAdd (((e.val % 3 : Nat) : ZMod 3), ((e.val / 3 % 3 : Nat) : ZMod 3)))
    ((if e.val / 9 % 2 = 0 then (1 : Kˣ) else -1), Multiplicative.ofAdd ((e.val / 18 : Nat) : ZMod 3))

theorem mul_ok : ∀ x y : Fin 54,
    (decG (mulC x y)).left = (decG x * decG y).left ∧
      (decG (mulC x y)).right = (decG x * decG y).right := by
  decide +kernel

theorem mul_dec (x y : Fin 54) : decG x * decG y = decG (mulC x y) := by
  obtain ⟨h1, h2⟩ := mul_ok x y
  exact (SemidirectProduct.ext h1 h2).symm

theorem inj_ok : ∀ x y : Fin 54,
    (decG x).left = (decG y).left → (decG x).right = (decG y).right → x = y := by
  decide +kernel

theorem dec_inj {x y : Fin 54} (h : decG x = decG y) : x = y :=
  inj_ok x y (by rw [h]) (by rw [h])

theorem surj_ok : ∀ (v : V) (c : C), ∃ x : Fin 54, (decG x).left = v ∧ (decG x).right = c := by
  decide +kernel

theorem surj (g : G) : ∃ x : Fin 54, decG x = g := by
  obtain ⟨x, h1, h2⟩ := surj_ok g.left g.right
  exact ⟨x, SemidirectProduct.ext h1 h2⟩

theorem one_ok : (decG 0).left = (1 : G).left ∧ (decG 0).right = (1 : G).right := by
  decide +kernel

theorem dec_zero : decG 0 = 1 := SemidirectProduct.ext one_ok.1 one_ok.2

theorem inv_ok : ∀ x : Fin 54, mulC x (invC x) = 0 := by
  decide +kernel

theorem inv_dec (x : Fin 54) : (decG x)⁻¹ = decG (invC x) := by
  apply inv_eq_of_mul_eq_one_right
  rw [mul_dec, inv_ok, dec_zero]

theorem comm_dec (x y : Fin 54) : comm (decG x) (decG y) = decG (cmC x y) := by
  simp only [comm, cmC, inv_dec, mul_dec]

end OMA.S_mo_479127.Pf
def TM : Nat := 25182566827522526757920782674415619229851872520016859947856271005719685696055852650846365874328664390698878477298032409410023655626577506552589740534792222258680765295212744658571446894549563184489789112758351875134946953588285470887118419720375285373599045487964468269292080709999536773759659178720644785888291369565220692118508953171290627342896640834837196542855240543814133845834255636836219515580622800067374011788017462717036688959999944809937783794090769573796772802912692877561257387142019369403117790230186325409943113843857217432475777296253729686354092782890061633652654136447925237782860411492684144254753142827135256005325383109215782759828498883776386887243441214112680064887326128440549639464618208410843032975146159299429462812474765756503837371471129412886561403420950941295223988913036295794703608385824418006288816126613839539559159584663121257821220893839450972786186995580321447770245172430614455197050675775059017318647835690161452055637273286716567304621372278624753281325318219363313321602825932857288868004259910442191722617755621041483016439440237725540619124766109309944927023743688011350143387258808237950353983049566556524770809941984809621376164236517290950457199201354112407493365177681263881583571614017804816032978416349392830325762623542002033399821607559942613286179564456083774316331664410353555256721788939325647693056233730365594779583607340497934902924363294576743278633164548080060816621771229611442898331695439289586678983559280445604113296415608032153314959355942188146534656408390980927560802456708742812959283901035871022209932534012372659123277760721167011232575983358994622592623677258312231638006771579377590903095324511223716077592739624565368039647330397428716883170745742330339592207128459633946148196702706501760587558506232170971217533022201341638103906861246437673361719615884115532250090977494875834942564901886396149018972355723848347794686112938811683091724360303639736293507984583705379482709480405754547266037283927978118348450579903649239750064899757890865509929235224857859461082573552558059878178843645168393693950213014001312747913453271303915013765156363804873597867375472172182880335952041322268860013665953198274369429536527654463693101598654182404956085805734755470199655400565892822907813936028967884194636026970107123425014766475803341054410622223082213874135090588708891602779554082924401346464184670738918039249588896238274471250056083152221251024140001357285908443409869840904989206771736186720278463501817655851983606916504968017971369657062911615929779186832405229037492995345911512354607938616585633067427287457678526914400423128974321492254337191279266263399973832017397695723189428150281520488482235303551663557502582750972833432447500186802350478838459801063376617980179510027217231141496028769881266059167675871922723595906851148435461412877046851465887485124033140353154604230380725116129039549510347469812505670931426365038008057035011505641885153542689872225018021104721115478590133770750607567768350956758191825212620938513084493888161026087939556937292102380832366405074520080769653013980623904239645623278075043525871607071200454528308832817353241610740821087443071720581282462920542676998119232132108428543467513754842385760764498185515362077889736747906933905620845972330825511605914256843097740431571932632324906724886479164955208525649916658889834948265965561769617853167018133367071971822317572232428955257087118776242393718153424823946523234006550092258133744502018833788553020470655316796683959029182226421872922824655557825558872283428600441517333846598735406827132697865324550561839385868924144326472915572125623292432855960274468305133117106190183732189692076202077404672088632391692830215930455037762324944995254355001414587084052768214692810652116007727037930828730253929293104541999447901989201383062388750872562352569027530870720221400433772239170522418159816439077954549331451561665076408890945524130615880703853419478597310561907037770274860449174404290669261696927012307680671469540463526640434389257433645844806727955700290064679071240563675943429652848325645627852507096045524294476209055425658869383710538843896637434609899934638551434011519257042687042538901949988668637031501962965617815872954678984884437995341279227490989353578346757577959704984602595090642819288132536313887500084233223283007524037187541794904610143750851386950601767376267584268852762124054864441998674212223210171351426245937138984478650339285217987261084123424541493414940464649565131626497546085672773954593938407764611868471658337235617037414191563703649094632263299637772411346628211957247131851621492053653237403501755915093584939311348166665170695178656427993211318241206152859590751247488916660531980391034065011274765049365203296310383992143973689341549291797032551043152064313116914173792043476259679067136046157308747288904116250792827168186932489295449262862743627115111670944983014060425445806992586074358767505249592856429846875743187699020282920934314638661637965743104545691358352416972358870722669728268734955791051618159286845138277289227625427685589066432264274627501073625388833441313128079957310145434661471779181299298306852252881661716844411911881660279188002026114872589011623393495172628997881625674927558564823782973292489616885660881044902939901778584327666016320
def TC : Nat := 130314831063973341143600651295981312846216952911453827954934782471894278247810944334139058035493787726655870271491227561326614766111248706856750124119992705085389150166865851045669579067257309140147729309426547879053539329192537445422943397537198416647535813126037268629260477126996120149911505173512637084352189938166635626253621129723783900219654609018848299495399765977375465381017626197959899801553355911746294378614153904460234177408991461085568541502845331892854197662529699911427071818466376605757056016133766208883870811521726634656487110814471482159442182645242680111832140959105968103924917970026232703448975186811048728101118846712131357392780188261061800631011294868401190104116264937353505589834052913937323408488780965650576341386469043959393187914665955313725017232643011114229109699212447334831742478521166844699433080187137092182773471726541147597529125855197303918376940915202282815327091264049774383387945368697623693936975627307557188227616687081847439901573574756160180124593315351544546798860905373391842198099789909351283567188098856355639566645501383354907758883585511792348611817810841806365553049447123412485626898290998976114080457695490320903854738694479690559855295699769061331016823070608426557819955711506911720333865884589981956140469187837241167852489063316159066692077850438207655736694174116983302647527875727995911713821928780136853084446516125913052361316928358010461490355382435710029688196330373998234020152070995629578117948948702610626499714369531951216549036776032775077335892803612429707878565514140476892893615833091158614662823377441107019395854458866435558614115045704437253365624893962490344353811502642921760659242258356241273492655722053421511360863099384174349956099147448034887495483366796544287630869484235889772246787182328682469177305968333853209461459978745481445641245281159307520095998413998130562131374771600558836855047952206835158636203515763939789482764731715359781847662773430722363423000699418877094243810039741098307139244054178504553899681879178398132881932842865951810623746515400177300926076930600990039266857766856351283935570332635164442359437512255092427894398497829042505570498531583534102688146994121880593887999525426395079849626991797429635037458277804640816763136558524516697135565095451512797486798253609321380999129699174212450705703020522757117870622774189118862590938322860219666865652673345978751582082545520664723478588208972589472726089572201004462945227578089732971671362882181725120860619635928762476102677840924656922532373686731244574091021202836826619383390931289124815131544065412553967931890278098359603308903376797578121168874415509840121880619135115334267172740253157654592001609661575727023689542188984644052286252746779320648322015532813485126291766831268861647658640697371353198671839759231595619014510298503664120577401641033023692506230541500701603710388452211241643376404975143414682103647913035727668407941313421418333050626233130916918078712880093975555725135263849709687565296045528808531497847293018862957007772844262446516618507687279680789945429200282168847209545616205325115509275799019385999147324066433115344874768103923763011552812813755863900296510046441265663244324314392847479081253349118374470400292837421738613565679680436661925861927426191134336484431496964626616112253947511224828217650213983621588935022192046907274090691589947764233252721932011290875923033585537407141076135832472209611082175759025896026715595016816659633038566647050393725333687930811886966907072937579866952765655142445547656538025768510810305628542144544897643770873395368356796267575400696696390456755144067264471985903758124087839905207292177825602069174058441770907611040063303595068486529278652470351739637733176679633169428141417869471153086135365028365594001207375962844826487332051350641107834131225789980424724876189712123045190986257100817690506016353429998872896925104286314431324656384908754147386463076083683366050669378799771860790523020521897527090832021758232291652660026576418681661167243597463268894320661003599333076598364321797937375551402771111234768748070145666067944452016753114654626417196140843911851196322733425355254944033165816777886629942499327896415769237992090236369005680844559117537097967591487674257935640582161052382371617867019441612285083627611964865974257875218957089572764187144715403848958756155009724200188162982820553146287287178544425606349363778842688030316728644297132847849052101237502399941272537634535527816047865527881210483299222244700454276917860337683593262730393043954471886963818731430478627583161325539309995059759875581208080123586882125811762223218802442483395226304491062354640296085012770060477625448152664778725759906660490021458091078484924921230842301409689306806850642243275019210965438684992603148010964072622861141305196385067589901849230993602951515626719964490117233813842491507864975665202514383976309996401434317623536817707051993373312235414809255620191497833425826736376902832835424568617291849336788980870400604413909893806293426149419111868974687155167405087062734368536195704450989450257600842016920960533802677489614480791727838630378969785460772528329304555367813440871735300673626431860470342935581762747705840020096071643607415365128902972658500163251087974132629681816160981805075327335248330875731968
def TI : Nat := 17325882260817311393214288809236152510649940144349695736096774630494802543867991133282529021792384

namespace OMA.S_mo_479127.Pf

def tmul (x y : Nat) : Nat := (TM >>> (6 * (x * 54 + y))) % 64
def tcm (x y : Nat) : Nat := (TC >>> (6 * (x * 54 + y))) % 64
def tinv (x : Nat) : Nat := (TI >>> (6 * x)) % 64

def mulF (x y : Fin 54) : Fin 54 := ⟨tmul x.val y.val % 54, Nat.mod_lt _ (by norm_num)⟩
def cmF (x y : Fin 54) : Fin 54 := ⟨tcm x.val y.val % 54, Nat.mod_lt _ (by norm_num)⟩
def invF (x : Fin 54) : Fin 54 := ⟨tinv x.val % 54, Nat.mod_lt _ (by norm_num)⟩

theorem mulF_eq : ∀ x y : Fin 54, mulF x y = mulC x y := by decide +kernel
theorem cmF_eq : ∀ x y : Fin 54, cmF x y = cmC x y := by decide +kernel
theorem invF_eq : ∀ x : Fin 54, invF x = invC x := by decide +kernel
def OKQ (cm mul : Fin 54 → Fin 54 → Fin 54) (inv : Fin 54 → Fin 54) (r11 t21 : Fin 54) : Prop :=
  r11 ≠ 0 → t21 ≠ 0 →
  ∀ z ∈ [inv (cm r11 t21)], z ≠ 0 →
  ∀ A ∈ [cm (inv t21) z], ∀ M12 ∈ [mul (mul (inv t21) z) t21],
  ∀ t22 : Fin 54, t22 ≠ 0 → cm r11 t22 = 0 →
  ∀ t11 : Fin 54, t11 ≠ 0 → cm t11 t22 = 0 → cm t11 t21 = A → cm t11 z = A →
  ∀ r22 : Fin 54, r22 ≠ 0 → cm r11 r22 = 0 → cm t11 r22 = 0 →
  ∀ B ∈ [cm (inv t22) z], ∀ M16 ∈ [mul (mul (inv t22) z) t22],
  ∀ R19 ∈ [mul (mul (mul B t21) (cm z (inv t22))) (inv t21)],
  ∀ t12 : Fin 54, t12 ≠ 0 → cm t12 r22 = M16 → cm t12 t22 = B → cm t12 z = B →
    cm t12 t21 = R19 →
  ∀ r21 : Fin 54, r21 ≠ 0 → cm r11 r21 = 0 → cm r11 z = cm (inv r21) z →
    cm t11 r21 = M12 → cm t12 r21 = B → False
def PM : Nat := 123447134775741856351897826187896819507701741336464096263556007823102036378705244906280641211428253137710242480883348554808391480305374788656865310736697455687150209895424446410040068587491217886198865396279887432689134363077528805924108186948113113529509924828663537542013657860466405092676402660981394651158926834376973861680787390208441169800020741978118561302990891320491818358082819205102266201390385345544004015107375411533032456305857066034964189942426807509362847241156437177753246007182966792332110521805725813283484371841794272440973020807093264438664748312645223420862885403464587695551193764791969163637718023983098241648963307028296499807088309169532459232405396965712564620645934767139917039986385553225859209703505240884655071166464

def pbit (r t : Fin 54) : Prop := (PM >>> (r.val * 54 + t.val)) % 2 = 1

instance (r t : Fin 54) : Decidable (pbit r t) := by unfold pbit; infer_instance

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_1_1 : OKQ cmF mulF invF 1 1 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_1_2 : OKQ cmF mulF invF 1 2 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_1_3 : OKQ cmF mulF invF 1 3 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_1_4 : OKQ cmF mulF invF 1 4 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_1_5 : OKQ cmF mulF invF 1 5 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_1_6 : OKQ cmF mulF invF 1 6 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_1_7 : OKQ cmF mulF invF 1 7 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_1_8 : OKQ cmF mulF invF 1 8 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_1_9 : OKQ cmF mulF invF 1 9 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_1_18 : OKQ cmF mulF invF 1 18 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_1_19 : OKQ cmF mulF invF 1 19 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_1_20 : OKQ cmF mulF invF 1 20 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_1_27 : OKQ cmF mulF invF 1 27 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_1_36 : OKQ cmF mulF invF 1 36 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_1_37 : OKQ cmF mulF invF 1 37 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_1_38 : OKQ cmF mulF invF 1 38 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_1_45 : OKQ cmF mulF invF 1 45 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_3_1 : OKQ cmF mulF invF 3 1 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_3_2 : OKQ cmF mulF invF 3 2 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_3_3 : OKQ cmF mulF invF 3 3 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_3_6 : OKQ cmF mulF invF 3 6 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_3_9 : OKQ cmF mulF invF 3 9 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_3_18 : OKQ cmF mulF invF 3 18 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_3_19 : OKQ cmF mulF invF 3 19 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_3_20 : OKQ cmF mulF invF 3 20 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_3_27 : OKQ cmF mulF invF 3 27 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_3_36 : OKQ cmF mulF invF 3 36 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_3_37 : OKQ cmF mulF invF 3 37 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_3_38 : OKQ cmF mulF invF 3 38 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_3_45 : OKQ cmF mulF invF 3 45 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_9_1 : OKQ cmF mulF invF 9 1 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_9_3 : OKQ cmF mulF invF 9 3 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_9_9 : OKQ cmF mulF invF 9 9 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_9_10 : OKQ cmF mulF invF 9 10 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_9_12 : OKQ cmF mulF invF 9 12 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_9_18 : OKQ cmF mulF invF 9 18 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_9_19 : OKQ cmF mulF invF 9 19 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_9_21 : OKQ cmF mulF invF 9 21 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_9_27 : OKQ cmF mulF invF 9 27 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_9_28 : OKQ cmF mulF invF 9 28 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_9_30 : OKQ cmF mulF invF 9 30 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_9_36 : OKQ cmF mulF invF 9 36 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_9_37 : OKQ cmF mulF invF 9 37 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_9_39 : OKQ cmF mulF invF 9 39 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_9_45 : OKQ cmF mulF invF 9 45 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_9_46 : OKQ cmF mulF invF 9 46 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_9_48 : OKQ cmF mulF invF 9 48 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_18_1 : OKQ cmF mulF invF 18 1 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_18_3 : OKQ cmF mulF invF 18 3 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_18_9 : OKQ cmF mulF invF 18 9 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_18_10 : OKQ cmF mulF invF 18 10 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_18_18 : OKQ cmF mulF invF 18 18 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_18_19 : OKQ cmF mulF invF 18 19 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_18_21 : OKQ cmF mulF invF 18 21 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_18_27 : OKQ cmF mulF invF 18 27 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_18_28 : OKQ cmF mulF invF 18 28 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_18_36 : OKQ cmF mulF invF 18 36 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_18_37 : OKQ cmF mulF invF 18 37 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_18_39 : OKQ cmF mulF invF 18 39 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_18_45 : OKQ cmF mulF invF 18 45 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_18_46 : OKQ cmF mulF invF 18 46 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_19_1 : OKQ cmF mulF invF 19 1 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_19_2 : OKQ cmF mulF invF 19 2 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_19_3 : OKQ cmF mulF invF 19 3 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_19_6 : OKQ cmF mulF invF 19 6 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_19_9 : OKQ cmF mulF invF 19 9 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_19_18 : OKQ cmF mulF invF 19 18 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_19_19 : OKQ cmF mulF invF 19 19 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_19_20 : OKQ cmF mulF invF 19 20 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_19_22 : OKQ cmF mulF invF 19 22 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_19_25 : OKQ cmF mulF invF 19 25 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_19_27 : OKQ cmF mulF invF 19 27 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_19_36 : OKQ cmF mulF invF 19 36 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_19_37 : OKQ cmF mulF invF 19 37 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_19_38 : OKQ cmF mulF invF 19 38 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_19_41 : OKQ cmF mulF invF 19 41 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_19_44 : OKQ cmF mulF invF 19 44 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_19_45 : OKQ cmF mulF invF 19 45 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_27_1 : OKQ cmF mulF invF 27 1 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_27_3 : OKQ cmF mulF invF 27 3 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_27_9 : OKQ cmF mulF invF 27 9 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_27_10 : OKQ cmF mulF invF 27 10 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_27_12 : OKQ cmF mulF invF 27 12 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_27_18 : OKQ cmF mulF invF 27 18 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_27_19 : OKQ cmF mulF invF 27 19 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_27_21 : OKQ cmF mulF invF 27 21 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_27_27 : OKQ cmF mulF invF 27 27 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_27_28 : OKQ cmF mulF invF 27 28 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_27_30 : OKQ cmF mulF invF 27 30 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_27_36 : OKQ cmF mulF invF 27 36 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_27_37 : OKQ cmF mulF invF 27 37 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_27_39 : OKQ cmF mulF invF 27 39 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_27_45 : OKQ cmF mulF invF 27 45 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_27_46 : OKQ cmF mulF invF 27 46 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_27_48 : OKQ cmF mulF invF 27 48 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_36_1 : OKQ cmF mulF invF 36 1 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_36_3 : OKQ cmF mulF invF 36 3 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_36_9 : OKQ cmF mulF invF 36 9 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_36_10 : OKQ cmF mulF invF 36 10 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_36_18 : OKQ cmF mulF invF 36 18 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_36_19 : OKQ cmF mulF invF 36 19 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_36_21 : OKQ cmF mulF invF 36 21 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_36_27 : OKQ cmF mulF invF 36 27 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_36_28 : OKQ cmF mulF invF 36 28 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_36_36 : OKQ cmF mulF invF 36 36 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_36_37 : OKQ cmF mulF invF 36 37 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_36_39 : OKQ cmF mulF invF 36 39 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_36_45 : OKQ cmF mulF invF 36 45 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_36_46 : OKQ cmF mulF invF 36 46 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_37_1 : OKQ cmF mulF invF 37 1 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_37_2 : OKQ cmF mulF invF 37 2 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_37_3 : OKQ cmF mulF invF 37 3 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_37_6 : OKQ cmF mulF invF 37 6 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_37_9 : OKQ cmF mulF invF 37 9 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_37_18 : OKQ cmF mulF invF 37 18 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_37_19 : OKQ cmF mulF invF 37 19 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_37_20 : OKQ cmF mulF invF 37 20 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_37_23 : OKQ cmF mulF invF 37 23 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_37_26 : OKQ cmF mulF invF 37 26 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_37_27 : OKQ cmF mulF invF 37 27 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_37_36 : OKQ cmF mulF invF 37 36 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_37_37 : OKQ cmF mulF invF 37 37 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_37_38 : OKQ cmF mulF invF 37 38 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_37_40 : OKQ cmF mulF invF 37 40 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_37_43 : OKQ cmF mulF invF 37 43 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_37_45 : OKQ cmF mulF invF 37 45 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_45_1 : OKQ cmF mulF invF 45 1 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_45_3 : OKQ cmF mulF invF 45 3 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_45_9 : OKQ cmF mulF invF 45 9 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_45_10 : OKQ cmF mulF invF 45 10 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_45_12 : OKQ cmF mulF invF 45 12 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_45_18 : OKQ cmF mulF invF 45 18 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_45_19 : OKQ cmF mulF invF 45 19 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_45_21 : OKQ cmF mulF invF 45 21 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_45_27 : OKQ cmF mulF invF 45 27 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_45_28 : OKQ cmF mulF invF 45 28 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_45_30 : OKQ cmF mulF invF 45 30 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_45_36 : OKQ cmF mulF invF 45 36 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_45_37 : OKQ cmF mulF invF 45 37 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_45_39 : OKQ cmF mulF invF 45 39 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_45_45 : OKQ cmF mulF invF 45 45 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_45_46 : OKQ cmF mulF invF 45 46 := by
  unfold OKQ
  decide +kernel

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem q_45_48 : OKQ cmF mulF invF 45 48 := by
  unfold OKQ
  decide +kernel

theorem qa_1 (t : Fin 54) (h : pbit 1 t) : OKQ cmF mulF invF 1 t := by
  have key : ∀ t : Fin 54, pbit 1 t → t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 18 ∨ t = 19 ∨ t = 20 ∨ t = 27 ∨ t = 36 ∨ t = 37 ∨ t = 38 ∨ t = 45 := by
    unfold pbit
    decide +kernel
  rcases key t h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact q_1_1
  · exact q_1_2
  · exact q_1_3
  · exact q_1_4
  · exact q_1_5
  · exact q_1_6
  · exact q_1_7
  · exact q_1_8
  · exact q_1_9
  · exact q_1_18
  · exact q_1_19
  · exact q_1_20
  · exact q_1_27
  · exact q_1_36
  · exact q_1_37
  · exact q_1_38
  · exact q_1_45

theorem qa_3 (t : Fin 54) (h : pbit 3 t) : OKQ cmF mulF invF 3 t := by
  have key : ∀ t : Fin 54, pbit 3 t → t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 6 ∨ t = 9 ∨ t = 18 ∨ t = 19 ∨ t = 20 ∨ t = 27 ∨ t = 36 ∨ t = 37 ∨ t = 38 ∨ t = 45 := by
    unfold pbit
    decide +kernel
  rcases key t h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact q_3_1
  · exact q_3_2
  · exact q_3_3
  · exact q_3_6
  · exact q_3_9
  · exact q_3_18
  · exact q_3_19
  · exact q_3_20
  · exact q_3_27
  · exact q_3_36
  · exact q_3_37
  · exact q_3_38
  · exact q_3_45

theorem qa_9 (t : Fin 54) (h : pbit 9 t) : OKQ cmF mulF invF 9 t := by
  have key : ∀ t : Fin 54, pbit 9 t → t = 1 ∨ t = 3 ∨ t = 9 ∨ t = 10 ∨ t = 12 ∨ t = 18 ∨ t = 19 ∨ t = 21 ∨ t = 27 ∨ t = 28 ∨ t = 30 ∨ t = 36 ∨ t = 37 ∨ t = 39 ∨ t = 45 ∨ t = 46 ∨ t = 48 := by
    unfold pbit
    decide +kernel
  rcases key t h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact q_9_1
  · exact q_9_3
  · exact q_9_9
  · exact q_9_10
  · exact q_9_12
  · exact q_9_18
  · exact q_9_19
  · exact q_9_21
  · exact q_9_27
  · exact q_9_28
  · exact q_9_30
  · exact q_9_36
  · exact q_9_37
  · exact q_9_39
  · exact q_9_45
  · exact q_9_46
  · exact q_9_48

theorem qa_18 (t : Fin 54) (h : pbit 18 t) : OKQ cmF mulF invF 18 t := by
  have key : ∀ t : Fin 54, pbit 18 t → t = 1 ∨ t = 3 ∨ t = 9 ∨ t = 10 ∨ t = 18 ∨ t = 19 ∨ t = 21 ∨ t = 27 ∨ t = 28 ∨ t = 36 ∨ t = 37 ∨ t = 39 ∨ t = 45 ∨ t = 46 := by
    unfold pbit
    decide +kernel
  rcases key t h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact q_18_1
  · exact q_18_3
  · exact q_18_9
  · exact q_18_10
  · exact q_18_18
  · exact q_18_19
  · exact q_18_21
  · exact q_18_27
  · exact q_18_28
  · exact q_18_36
  · exact q_18_37
  · exact q_18_39
  · exact q_18_45
  · exact q_18_46

theorem qa_19 (t : Fin 54) (h : pbit 19 t) : OKQ cmF mulF invF 19 t := by
  have key : ∀ t : Fin 54, pbit 19 t → t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 6 ∨ t = 9 ∨ t = 18 ∨ t = 19 ∨ t = 20 ∨ t = 22 ∨ t = 25 ∨ t = 27 ∨ t = 36 ∨ t = 37 ∨ t = 38 ∨ t = 41 ∨ t = 44 ∨ t = 45 := by
    unfold pbit
    decide +kernel
  rcases key t h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact q_19_1
  · exact q_19_2
  · exact q_19_3
  · exact q_19_6
  · exact q_19_9
  · exact q_19_18
  · exact q_19_19
  · exact q_19_20
  · exact q_19_22
  · exact q_19_25
  · exact q_19_27
  · exact q_19_36
  · exact q_19_37
  · exact q_19_38
  · exact q_19_41
  · exact q_19_44
  · exact q_19_45

theorem qa_27 (t : Fin 54) (h : pbit 27 t) : OKQ cmF mulF invF 27 t := by
  have key : ∀ t : Fin 54, pbit 27 t → t = 1 ∨ t = 3 ∨ t = 9 ∨ t = 10 ∨ t = 12 ∨ t = 18 ∨ t = 19 ∨ t = 21 ∨ t = 27 ∨ t = 28 ∨ t = 30 ∨ t = 36 ∨ t = 37 ∨ t = 39 ∨ t = 45 ∨ t = 46 ∨ t = 48 := by
    unfold pbit
    decide +kernel
  rcases key t h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact q_27_1
  · exact q_27_3
  · exact q_27_9
  · exact q_27_10
  · exact q_27_12
  · exact q_27_18
  · exact q_27_19
  · exact q_27_21
  · exact q_27_27
  · exact q_27_28
  · exact q_27_30
  · exact q_27_36
  · exact q_27_37
  · exact q_27_39
  · exact q_27_45
  · exact q_27_46
  · exact q_27_48

theorem qa_36 (t : Fin 54) (h : pbit 36 t) : OKQ cmF mulF invF 36 t := by
  have key : ∀ t : Fin 54, pbit 36 t → t = 1 ∨ t = 3 ∨ t = 9 ∨ t = 10 ∨ t = 18 ∨ t = 19 ∨ t = 21 ∨ t = 27 ∨ t = 28 ∨ t = 36 ∨ t = 37 ∨ t = 39 ∨ t = 45 ∨ t = 46 := by
    unfold pbit
    decide +kernel
  rcases key t h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact q_36_1
  · exact q_36_3
  · exact q_36_9
  · exact q_36_10
  · exact q_36_18
  · exact q_36_19
  · exact q_36_21
  · exact q_36_27
  · exact q_36_28
  · exact q_36_36
  · exact q_36_37
  · exact q_36_39
  · exact q_36_45
  · exact q_36_46

theorem qa_37 (t : Fin 54) (h : pbit 37 t) : OKQ cmF mulF invF 37 t := by
  have key : ∀ t : Fin 54, pbit 37 t → t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 6 ∨ t = 9 ∨ t = 18 ∨ t = 19 ∨ t = 20 ∨ t = 23 ∨ t = 26 ∨ t = 27 ∨ t = 36 ∨ t = 37 ∨ t = 38 ∨ t = 40 ∨ t = 43 ∨ t = 45 := by
    unfold pbit
    decide +kernel
  rcases key t h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact q_37_1
  · exact q_37_2
  · exact q_37_3
  · exact q_37_6
  · exact q_37_9
  · exact q_37_18
  · exact q_37_19
  · exact q_37_20
  · exact q_37_23
  · exact q_37_26
  · exact q_37_27
  · exact q_37_36
  · exact q_37_37
  · exact q_37_38
  · exact q_37_40
  · exact q_37_43
  · exact q_37_45

theorem qa_45 (t : Fin 54) (h : pbit 45 t) : OKQ cmF mulF invF 45 t := by
  have key : ∀ t : Fin 54, pbit 45 t → t = 1 ∨ t = 3 ∨ t = 9 ∨ t = 10 ∨ t = 12 ∨ t = 18 ∨ t = 19 ∨ t = 21 ∨ t = 27 ∨ t = 28 ∨ t = 30 ∨ t = 36 ∨ t = 37 ∨ t = 39 ∨ t = 45 ∨ t = 46 ∨ t = 48 := by
    unfold pbit
    decide +kernel
  rcases key t h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact q_45_1
  · exact q_45_3
  · exact q_45_9
  · exact q_45_10
  · exact q_45_12
  · exact q_45_18
  · exact q_45_19
  · exact q_45_21
  · exact q_45_27
  · exact q_45_28
  · exact q_45_30
  · exact q_45_36
  · exact q_45_37
  · exact q_45_39
  · exact q_45_45
  · exact q_45_46
  · exact q_45_48

theorem okqF2 (r11 t21 : Fin 54) (hr : r11 = 1 ∨ r11 = 3 ∨ r11 = 9 ∨ r11 = 18 ∨ r11 = 19 ∨ r11 = 27 ∨ r11 = 36 ∨ r11 = 37 ∨ r11 = 45) (h : pbit r11 t21) : OKQ cmF mulF invF r11 t21 := by
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact qa_1 t21 h
  · exact qa_3 t21 h
  · exact qa_9 t21 h
  · exact qa_18 t21 h
  · exact qa_19 t21 h
  · exact qa_27 t21 h
  · exact qa_36 t21 h
  · exact qa_37 t21 h
  · exact qa_45 t21 h


theorem okqC2 (r11 t21 : Fin 54) (hr : r11 = 1 ∨ r11 = 3 ∨ r11 = 9 ∨ r11 = 18 ∨ r11 = 19 ∨ r11 = 27 ∨ r11 = 36 ∨ r11 = 37 ∨ r11 = 45) (h : pbit r11 t21) : OKQ cmC mulC invC r11 t21 := by
  have e1 : cmF = cmC := funext fun x => funext fun y => cmF_eq x y
  have e2 : mulF = mulC := funext fun x => funext fun y => mulF_eq x y
  have e3 : invF = invC := funext fun x => invF_eq x
  have := okqF2 r11 t21 hr h
  rw [e1, e2, e3] at this
  exact this

theorem conj_pairF : ∀ x y : Fin 54, x ≠ 0 → y ≠ 0 → ∃ g : Fin 54,
    (mulF (mulF g x) (invF g) = 1 ∨ mulF (mulF g x) (invF g) = 3 ∨ mulF (mulF g x) (invF g) = 9 ∨ mulF (mulF g x) (invF g) = 18 ∨ mulF (mulF g x) (invF g) = 19 ∨ mulF (mulF g x) (invF g) = 27 ∨ mulF (mulF g x) (invF g) = 36 ∨ mulF (mulF g x) (invF g) = 37 ∨ mulF (mulF g x) (invF g) = 45) ∧ pbit (mulF (mulF g x) (invF g)) (mulF (mulF g y) (invF g)) := by
  unfold pbit
  decide +kernel

theorem conj_pair (x y : Fin 54) (hx : x ≠ 0) (hy : y ≠ 0) : ∃ g : Fin 54,
    (mulC (mulC g x) (invC g) = 1 ∨ mulC (mulC g x) (invC g) = 3 ∨ mulC (mulC g x) (invC g) = 9 ∨ mulC (mulC g x) (invC g) = 18 ∨ mulC (mulC g x) (invC g) = 19 ∨ mulC (mulC g x) (invC g) = 27 ∨ mulC (mulC g x) (invC g) = 36 ∨ mulC (mulC g x) (invC g) = 37 ∨ mulC (mulC g x) (invC g) = 45) ∧ pbit (mulC (mulC g x) (invC g)) (mulC (mulC g y) (invC g)) := by
  obtain ⟨g, h1, h2⟩ := conj_pairF x y hx hy
  refine ⟨g, ?_, ?_⟩
  · simpa only [mulF_eq, invF_eq] using h1
  · simpa only [mulF_eq, invF_eq] using h2

theorem inv_inv_ok : ∀ x : Fin 54, invC (invC x) = x := by
  decide +kernel

theorem dec_eq_iff {x y : Fin 54} : decG x = decG y ↔ x = y :=
  ⟨dec_inj, fun h => h ▸ rfl⟩

theorem dec_eq_one {x : Fin 54} : decG x = 1 ↔ x = 0 := by rw [← dec_zero, dec_eq_iff]

theorem ne_zero_of {x : Fin 54} (h : decG x ≠ 1) : x ≠ 0 := fun hx => h (hx ▸ dec_zero)

theorem rel_conj (φ : G ≃* G) (r11 t11 r12 t12 r21 t21 r22 t22 z : G)
    (h : Relations r11 t11 r12 t12 r21 t21 r22 t22 z) :
    Relations (φ r11) (φ t11) (φ r12) (φ t12) (φ r21) (φ t21) (φ r22) (φ t22) (φ z) := by
  have c : ∀ x y : G, comm (φ x) (φ y) = φ (comm x y) := by
    intro x y; simp [comm]
  unfold Relations at h ⊢
  simp only [← map_inv, c, ← map_mul, MulEquiv.apply_eq_iff_eq, EmbeddingLike.map_eq_one_iff]
  exact h

end OMA.S_mo_479127.Pf

open OMA.S_mo_479127.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_479127.main := by
  intro r11 t11 r12 t12 r21 t21 r22 t22 z h1 h2 h3 h4 h5 h6 h7 h8 h9 hrel
  obtain ⟨a0, rfl⟩ := surj r11
  obtain ⟨b6, rfl⟩ := surj t21
  obtain ⟨g, hr, hb⟩ := conj_pair a0 b6 (ne_zero_of h1) (ne_zero_of h6)
  have hrel2 := rel_conj (MulAut.conj (decG g)) _ _ _ _ _ _ _ _ _ hrel
  have nz : ∀ (x : G) (a : Fin 54), decG a = MulAut.conj (decG g) x → x ≠ 1 → a ≠ 0 := by
    intro x a ha hx h0
    apply hx
    have : MulAut.conj (decG g) x = 1 := by rw [← ha, h0, dec_zero]
    simpa using this
  obtain ⟨a2, ha2⟩ := surj (MulAut.conj (decG g) t11)
  obtain ⟨a3, ha3⟩ := surj (MulAut.conj (decG g) r12)
  obtain ⟨a4, ha4⟩ := surj (MulAut.conj (decG g) t12)
  obtain ⟨a5, ha5⟩ := surj (MulAut.conj (decG g) r21)
  obtain ⟨a7, ha7⟩ := surj (MulAut.conj (decG g) r22)
  obtain ⟨a8, ha8⟩ := surj (MulAut.conj (decG g) t22)
  obtain ⟨a9, ha9⟩ := surj (MulAut.conj (decG g) z)
  have ha1 : decG (mulC (mulC g a0) (invC g)) = MulAut.conj (decG g) (decG a0) := by
    simp [MulAut.conj_apply, mul_dec, inv_dec]
  have ha6 : decG (mulC (mulC g b6) (invC g)) = MulAut.conj (decG g) (decG b6) := by
    simp [MulAut.conj_apply, mul_dec, inv_dec]
  have n1 := nz _ _ ha1 h1
  have n2 := nz _ _ ha2 h2
  have n4 := nz _ _ ha4 h4
  have n5 := nz _ _ ha5 h5
  have n6 := nz _ _ ha6 h6
  have n7 := nz _ _ ha7 h7
  have n8 := nz _ _ ha8 h8
  have n9 := nz _ _ ha9 h9
  rw [← ha1, ← ha2, ← ha3, ← ha4, ← ha5, ← ha6, ← ha7, ← ha8, ← ha9] at hrel2
  generalize mulC (mulC g a0) (invC g) = a1 at hr hb hrel2 n1
  generalize mulC (mulC g b6) (invC g) = a6 at hb hrel2 n6
  unfold Relations at hrel2
  simp only [comm_dec, inv_dec, mul_dec, dec_eq_one, dec_eq_iff] at hrel2
  obtain ⟨R1, R2, R3, R4, R5, R6, R7, R8, R9, R10, R11, R12, R13, R14, R15, R16, R17, R18, R19, R20⟩ := hrel2
  have hz : a9 = invC (cmC a1 a6) := by rw [R4, inv_inv_ok]
  exact okqC2 a1 a6 hr hb n1 n6 a9 (by simp [hz]) n9
    _ (by simp) _ (by simp) a8 n8 R3 a2 n2 R13 R14 R15
    a7 n7 R1 R11 _ (by simp) _ (by simp) _ (by simp)
    a4 n4 R16 R18 R20 R19 a5 n5 R2 R5 R12 R17
