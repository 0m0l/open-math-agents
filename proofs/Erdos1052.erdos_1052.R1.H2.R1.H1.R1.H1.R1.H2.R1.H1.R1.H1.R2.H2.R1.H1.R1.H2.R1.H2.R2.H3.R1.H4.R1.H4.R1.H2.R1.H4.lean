import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1_H2_R1
import Mathlib

/-!
The two remaining windows at 751 and 6091 correspond to states 1191 and 1559.
We continue their searches to empty frontiers. Splitting at subtree boundaries
keeps each kernel check small. The two trees have 7609 and 2520 nodes.

The certificate follows @NathanNT's plan in desk note 2495812. It uses
@astandrik's H4FourCases leaf table and step lemma (faa5cabf), with the
seven-window and two-window splits (ee94fe72 and 1d3dfba0). The underlying
FastSharp checker and its proof are from @AmitPinchasi (987c02ab, PR 129271).
-/

open private H4FourCases.publishedCount H4FourCases.leafTable H4FourCases.Leads
  H4FourCases.step H4FourCases.MatchesPrefix from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1

namespace TwoWindows

private abbrev State := ℕ × ℕ × List ℕ × ℕ × ℕ

private abbrev Gate (Q : State → Prop) : Prop :=
  ∀ (s : State) (fr : List State), H4FourCases.publishedCount H4FourCases.leafTable fr s ≠ 0 →
    (∀ child ∈ fr, Q child) → Q s

/-- One finite search segment and its continuation at every cut. -/
private structure Segment (root : State) where
  frontier : List State
  checked : H4FourCases.publishedCount H4FourCases.leafTable frontier root ≠ 0
  continuation : ∀ Q : State → Prop, Gate Q → ∀ child ∈ frontier, Q child

private theorem Segment.close {s : State} (c : Segment s) (Q : State → Prop) (next : Gate Q) :
    Q s :=
  next s c.frontier c.checked (c.continuation Q next)

private def s1191_0 : State := (2570736642720156755823689475716337707069531595574104016694877880320, 1604898816714002297406872053117588504488063086152236067235053425685, [1994623, 1048573, 262111, 131071, 4583, 761, 751, 73, 43], 1994623, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1191_0 : Segment s1191_0 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1191_1 : State := (2876393678079123145773814752230402224491465366721019584101105008640, 1795719797404293083527157888009563569053870188868312576231271194215, [1994623, 1048447, 524287, 293311, 131071, 761, 751, 73, 43], 1994623, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1191_1 : Segment s1191_1 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1191_2 : State := (2623435989201172585994727693902607779204054384640, 1637804942869829925897340219287106195458404104345, [293311, 131071, 15583, 8191, 761, 751, 73, 43], 293311, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1191_2 : Segment s1191_2 where
  frontier := [s1191_1]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    exact c1191_1.close Q next

private def s1191_3 : State := (68238695277028761808843810717575413760, 42601727885784689756902974245514054745, [15583, 8191, 4583, 761, 751, 73, 43], 15583, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1191_3 : Segment s1191_3 where
  frontier := [s1191_0, s1191_2]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact c1191_0.close Q next
    · exact c1191_2.close Q next

private def s1191_4 : State := (285315689718021823515931986121463753415823015400381952346993293088477068438452305920, 178121182820142271484162821401214930826423804816140430082717766390969303945811896645, [74419711, 33554167, 6152191, 1048573, 15583, 6143, 5503, 73], 74419711, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1191_4 : Segment s1191_4 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1191_5 : State := (3833872532562633721505560060773464877367746537374156357216126999906651996160, 2393467811506850268259746687288464891061237859632919430212753263593959723195, [33554167, 6152191, 1048573, 15583, 6143, 5503, 761, 191, 73], 33554167, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1191_5 : Segment s1191_5 where
  frontier := [s1191_4]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    exact c1191_4.close Q next

private def s1191_6 : State := (511043015526222222298678949431837500921096756419501548014376862514241098522807489704220426240, 319041638952497243807443227638355458200821529176243330366795978038191914405287051247796830985, [1073733343, 255311743, 1572607, 524287, 5503, 761, 751, 191, 73], 1073733343, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1191_6 : Segment s1191_6 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1191_7 : State := (475949655826486303380254296574995347188451247742476318230438471429495905198234664960, 297133027517892069229932843426988052657336104701969127885037633629853584983890223895, [255311743, 33554167, 1572607, 524287, 5503, 761, 751, 191, 73], 255311743, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1191_7 : Segment s1191_7 where
  frontier := [s1191_6]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    exact c1191_6.close Q next

private def s1191_8 : State := (67290832967316492735212701183854604661518451654912400225689294239804829243654799360, 42009337063933361735110923862314833873290121633390275855617945905393986477871929495, [49217527, 16777183, 1994623, 1572607, 131071, 5503, 761, 191, 73], 49217527, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1191_8 : Segment s1191_8 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1191_9 : State := (55557635000056655664601460010456149694402834188441970998573405306880, 34684359246512750798549001835005509892773461033041802665010147515295, [4194271, 1994623, 1572607, 524287, 5503, 761, 751, 191, 73], 4194271, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1191_9 : Segment s1191_9 where
  frontier := [s1191_7]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    exact c1191_7.close Q next

private def s1191_10 : State := (6640887432657543071410361506088042535019625992641576960, 4145876544676918842154575652566861459795516785838871615, [1572607, 524287, 131071, 15583, 5503, 761, 751, 191, 73], 1572607, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1191_10 : Segment s1191_10 where
  frontier := [s1191_8, s1191_9]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact c1191_8.close Q next
    · exact c1191_9.close Q next

private def s1191_11 : State := (4427970542443794364877355581228610761941735833474170880, 2764361474978498010675616893310910876959192234727063485, [1048573, 131071, 15583, 6143, 5503, 761, 751, 191, 73], 1048573, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1191_11 : Segment s1191_11 where
  frontier := [s1191_5]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    exact c1191_5.close Q next

private def s1191_12 : State := (110064103723527237078390146277209345002415319349512601372682504676311040, 68712478169272757480352007194458100486826543324381899822848063487461765, [72800653, 6152191, 1048447, 131071, 5503, 761, 191], 72800653, 5)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1191_12 : Segment s1191_12 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1191_13 : State := (41998886689444545155886863689532834138878102374000582608518552111740535418388480, 26219698294085997872638104883168180332247396518136454688435747436738251848029865, [306151423, 67108351, 49217527, 1048447, 5503, 761, 487, 191], 306151423, 5)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1191_13 : Segment s1191_13 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1191_14 : State := (137183378540955423274094794638397089862558020876625361077917286158827520, 85642908457381228218684794037910385058858264781400198451586969879079255, [67108351, 49217527, 1048447, 9343, 5503, 761, 487, 191], 67108351, 5)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1191_14 : Segment s1191_14 where
  frontier := [s1191_13]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    exact c1191_13.close Q next

private def s1191_15 : State := (2044207232818881072717965040154720084059850268363397764229365760, 1276188539595932378351612216457388217732518338610349678411662505, [49217527, 1048447, 131071, 9343, 5503, 761, 487, 191], 49217527, 5)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1191_15 : Segment s1191_15 where
  frontier := [s1191_14]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    exact c1191_14.close Q next

private def s1191_16 : State := (2787287052306963146830429895593234383135984011156053206855843840, 1740089632243839236755735289948850641334707141653017195512220065, [67108351, 6152191, 1048447, 9343, 5503, 761, 487, 191], 67108351, 5)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1191_16 : Segment s1191_16 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1191_17 : State := (41534130540218945427693260826807882022434167525914705920, 25929554314988893658789727823126672287547449074602014815, [6152191, 1048447, 131071, 9343, 5503, 761, 487, 191], 6152191, 5)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1191_17 : Segment s1191_17 where
  frontier := [s1191_12, s1191_15, s1191_16]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact c1191_12.close Q next
    · exact c1191_15.close Q next
    · exact c1191_16.close Q next

private def s1191_18 : State := (6751110911398562565617792947100461432678656245760, 4214686168714348052391372085672676984109799106465, [1048447, 131071, 9343, 5503, 761, 751, 487, 191], 1048447, 5)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1191_18 : Segment s1191_18 where
  frontier := [s1191_17]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    exact c1191_17.close Q next

private def s1191_19 : State := (174553861089096527949354439996188251269310516253462937058812113075591975655059680455745863680, 108973116144610665402493035202067509400484021675408367589954699120465429797267396460038578035, [2885156863, 72800653, 6152191, 1048573, 524221, 761, 191], 2885156863, 5)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1191_19 : Segment s1191_19 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1191_20 : State := (83623286815718124871291175310628751881289453264865904734714507990720070158762639360, 52205606686573227315405197754159494352743630163553179868172283622059273952643127215, [74419711, 49217527, 1048573, 524221, 9343, 5503, 487], 74419711, 5)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1191_20 : Segment s1191_20 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1191_21 : State := (1123671196358810483857975361563193793081185980199250230029303365091228385280, 701502410921391878495808694475573740843250925330161250803194917298983786065, [49217527, 1048573, 524221, 9343, 5503, 761, 487, 191], 49217527, 5)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1191_21 : Segment s1191_21 where
  frontier := [s1191_20]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    exact c1191_20.close Q next

private def s1191_22 : State := (22830711781355830871025772801169408448981549422783895811047303413760, 14253101561185548361578766330042826833685709672697721094422215023095, [6152191, 1048573, 524221, 9343, 5503, 761, 487, 191], 6152191, 5)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1191_22 : Segment s1191_22 where
  frontier := [s1191_19, s1191_21]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact c1191_19.close Q next
    · exact c1191_21.close Q next

private def s1191_23 : State := (3710988178092593805756675474557589953138905519005891853025280, 2316752123135570459626296766476012665030346046261847379969545, [1048573, 524221, 9343, 5503, 761, 751, 487, 191], 1048573, 5)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1191_23 : Segment s1191_23 where
  frontier := [s1191_22]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    exact c1191_22.close Q next

private def s1191_24 : State := (12876722166821599131808839697075770249707520, 8038914231441072467472761733005672872264895, [262111, 9343, 5503, 761, 751, 487, 191], 262111, 5)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1191_24 : Segment s1191_24 where
  frontier := [s1191_23]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    exact c1191_23.close Q next

private def s1191_25 : State := (6439147112111008429238067073522445970309120, 4019932498938284960891081843595982423632095, [131071, 9343, 8191, 5503, 761, 751, 487, 191], 131071, 5)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1191_25 : Segment s1191_25 where
  frontier := [s1191_18]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    exact c1191_18.close Q next

private def s1191_26 : State := (41364777140713231876514221167632528912873605206824567439360, 25823894320113999758635125855739056703274061590177241911395, [524221, 131071, 28031, 15583, 5503, 761, 751, 191], 524221, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1191_26 : Segment s1191_26 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1191_27 : State := (2296775862010298660917191404886790420561920, 1433888761972172769819405898479435433224895, [28031, 15583, 8191, 5503, 761, 751, 191], 28031, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1191_27 : Segment s1191_27 where
  frontier := [s1191_26]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    exact c1191_26.close Q next

private def s1191_28 : State := (49126793763053958352951561535052840960, 30669885016046913206514651170708870945, [9343, 8191, 5503, 761, 751, 487, 191], 9343, 5)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1191_28 : Segment s1191_28 where
  frontier := [s1191_24, s1191_25]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact c1191_24.close Q next
    · exact c1191_25.close Q next

private def s1191_29 : State := (3943182290484853249648295285882880, 2461894217826709736639198806092895, [6143, 5503, 761, 751, 487, 191, 73], 6143, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1191_29 : Segment s1191_29 where
  frontier := [s1191_10, s1191_11]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact c1191_10.close Q next
    · exact c1191_11.close Q next

private def s1191_30 : State := (5257576387313137666197727047843840, 3282659211821354298032179296875615, [8191, 5503, 761, 751, 487, 191, 73], 8191, 5)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1191_30 : Segment s1191_30 where
  frontier := [s1191_27, s1191_28]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact c1191_27.close Q next
    · exact c1191_28.close Q next

private def s1191_31 : State := (1792037253189189663584228832796833966777528483840, 1118768890532489632060953463420489515908488657645, [262111, 131071, 9343, 5843, 761, 751, 191, 43], 262111, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1191_31 : Segment s1191_31 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1191_32 : State := (5582353998448033524938138965770240, 3485476608154129231946578889995315, [8191, 5843, 761, 751, 191, 73, 43], 8191, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1191_32 : Segment s1191_32 where
  frontier := [s1191_31]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    exact c1191_31.close Q next

private def s1191_33 : State := (139235784786336129106438860848656955468566031950273818132480, 86924540363404706092459461067590979144352288628265792875235, [524221, 144167, 131071, 9343, 761, 487, 191, 43], 524221, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1191_33 : Segment s1191_33 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1191_34 : State := (7028778315690940887147948215429297854218240, 4388103674563379567521847834723072218564055, [131071, 9343, 8191, 6007, 761, 487, 191, 43], 131071, 5)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1191_34 : Segment s1191_34 where
  frontier := [s1191_33]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    exact c1191_33.close Q next

private def s1191_35 : State := (768162087411576162872006765656633738042194001920, 479561696974136766292655481887731236401438009435, [524287, 16381, 15583, 6007, 761, 191, 73, 43], 524287, 5)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1191_35 : Segment s1191_35 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1191_36 : State := (112795386306969786107794235988156921568485703680, 70418108110999788735151853570798991867775854755, [50221, 15583, 8191, 6007, 761, 191], 50221, 5)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1191_36 : Segment s1191_36 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1191_37 : State := (1465152907202865911239636927903430439075840, 914693091711480098290927453642244107524005, [16381, 15583, 6007, 761, 191, 73, 43], 16381, 5)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1191_37 : Segment s1191_37 where
  frontier := [s1191_35]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    exact c1191_35.close Q next

private def s1191_38 : State := (89436754193802094447542237083593605120, 55838660137444606452043675822125884105, [15583, 8191, 6007, 761, 191, 73, 43], 15583, 5)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1191_38 : Segment s1191_38 where
  frontier := [s1191_36, s1191_37]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact c1191_36.close Q next
    · exact c1191_37.close Q next

private def s1191_39 : State := (53625322843101050469573579524454481920, 33478829600471344290665729526158129705, [9343, 8191, 6007, 761, 487, 191, 43], 9343, 5)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1191_39 : Segment s1191_39 where
  frontier := [s1191_34]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    exact c1191_34.close Q next

private def s1191_40 : State := (4398134006983461704619720305541120, 2745991071356092181126122027690445, [6277, 6007, 761, 487, 191], 6277, 5)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1191_40 : Segment s1191_40 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1191_41 : State := (5739011434407218586212925890887680, 3583306175796997141246465752558935, [8191, 6007, 761, 487, 191, 73, 43], 8191, 5)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1191_41 : Segment s1191_41 where
  frontier := [s1191_38, s1191_39]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact c1191_38.close Q next
    · exact c1191_39.close Q next

private def s1191_42 : State := (175246907063877235581228906016867987279108065491681280, 109405866461880957814756214698094525066313296521963645, [892351, 131071, 16381, 15583, 6143, 761, 751, 43], 892351, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1191_42 : Segment s1191_42 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1191_43 : State := (308840780346667964763821034113639832419295946730373120, 192808022223339501413894674324034305761925245002824765, [1572607, 131071, 16381, 15583, 761, 751, 191, 73, 43], 1572607, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1191_43 : Segment s1191_43 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1191_44 : State := (196387644185116675461285351539379064852331888640, 122604072233774554872192909178220817891517235395, [131071, 16381, 15583, 6143, 761, 751, 191, 73, 43], 131071, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1191_44 : Segment s1191_44 where
  frontier := [s1191_42, s1191_43]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact c1191_42.close Q next
    · exact c1191_43.close Q next

private def s1191_45 : State := (8310733547017325508525920716872005345142929297641868769330462720, 5188351844294174497336427005919857452564686710641457840425172405, [1048447, 524287, 131071, 50221, 15583, 6143, 761, 751, 191], 1048447, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1191_45 : Segment s1191_45 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1191_46 : State := (7926700749123776771500275375480715634101957653256879472640, 4948606695707245571150880307654900488593783673033980583115, [524287, 131071, 50221, 15583, 8191, 6143, 761, 751, 191], 524287, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1191_46 : Segment s1191_46 where
  frontier := [s1191_45]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    exact c1191_45.close Q next

private def s1191_47 : State := (2296775862010298660917191404886790420561920, 1433909955936733011820855983310611469019095, [25111, 15583, 8191, 6143, 761, 751, 191], 25111, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1191_47 : Segment s1191_47 where
  frontier := [s1191_46]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    exact c1191_46.close Q next

private def s1191_48 : State := (91461287910572581272586468815179612160, 57102861532266059170118911365959598145, [15583, 8191, 6143, 761, 751, 191, 73, 43], 15583, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1191_48 : Segment s1191_48 where
  frontier := [s1191_44, s1191_47]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact c1191_44.close Q next
    · exact c1191_47.close Q next

private def s1191_49 : State := (5868922478861176929709090658058240, 3664433134330107114812225589806815, [8191, 6143, 761, 751, 487, 191, 73, 43], 8191, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1191_49 : Segment s1191_49 where
  frontier := [s1191_48]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    exact c1191_48.close Q next

private def s1191_50 : State := (200670838247747800870108957839228803571441991680, 125278489567215184914985331419777319535252105905, [131071, 16381, 15583, 6277, 761, 751, 191], 131071, 5)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1191_50 : Segment s1191_50 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1191_51 : State := (43066239268642605995256187309773513889597564523642880, 26886146178734026882244224644935596355811779999146195, [262111, 131071, 15583, 9343, 9011, 761, 191, 43], 262111, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1191_51 : Segment s1191_51 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1191_52 : State := (641793992591935750268277227520, 400764157223947539742666255265, [5503, 761, 751, 487, 191, 73], 5503, 5)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1191_52 : Segment s1191_52 where
  frontier := [s1191_29, s1191_30]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact c1191_29.close Q next
    · exact c1191_30.close Q next

private def s1191_53 : State := (534517380458109280383318097920, 333763789307169103151124740665, [4583, 761, 751, 487, 73, 43], 4583, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1191_53 : Segment s1191_53 where
  frontier := [s1191_3]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    exact c1191_3.close Q next

private def s1191_54 : State := (481345494443951812701207920640, 300554911296244138927491120385, [4127, 761, 751, 487, 191, 73], 4127, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1191_54 : Segment s1191_54 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1191_55 : State := (955228268043811349236505640960, 596521753919926276218822332705, [8191, 761, 751, 487, 191, 73, 43], 8191, 5)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1191_55 : Segment s1191_55 where
  frontier := [s1191_51]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    exact c1191_51.close Q next

private def s1191_56 : State := (481345494443951812701207920640, 300679510620685156930750828795, [2063, 1523, 751, 487, 191, 73], 2063, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1191_56 : Segment s1191_56 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1191_57 : State := (176284744348636444864020480, 110148865154847712559081705, [1151, 751, 487, 191, 127, 73, 43], 1151, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1191_57 : Segment s1191_57 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1191_58 : State := (116605013188941815092346880, 72826486866063518034284255, [761, 751, 487, 191, 73, 43], 761, 5)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1191_58 : Segment s1191_58 where
  frontier := [s1191_49, s1191_32, s1191_50, s1191_40, s1191_41, s1191_52, s1191_53, s1191_54, s1191_55]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c1191_49.close Q next
    · exact c1191_32.close Q next
    · exact c1191_50.close Q next
    · exact c1191_40.close Q next
    · exact c1191_41.close Q next
    · exact c1191_52.close Q next
    · exact c1191_53.close Q next
    · exact c1191_54.close Q next
    · exact c1191_55.close Q next

private def s1191 : State := (153024951691524691722240, 95698405868677421858455, [751, 487, 191, 127, 73, 43], 751, 4)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1191 : Segment s1191 where
  frontier := [s1191_56, s1191_57, s1191_58]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact c1191_56.close Q next
    · exact c1191_57.close Q next
    · exact c1191_58.close Q next

private def s1559_0 : State := (3955064966120311240477948932020963196830806350405696131995466515686131623494942720, 2469127618160859277171218674539305892691544659681084237236188652239222778957824055, [7995391, 6152191, 783487, 524287, 16381, 8221, 6091, 73], 7995391, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1559_0 : Segment s1559_0 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1559_1 : State := (338437586172253796623618875516575369078972425520199958714988248525921320960, 211284932109601608179283592193835718813096197376804231085943176519359976905, [4209151, 783487, 524287, 16381, 6091, 751, 73, 61], 4209151, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1559_1 : Segment s1559_1 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1559_2 : State := (747455478171059390822465128315937581363243467299255361915674738701096010508671144235524224450560, 466632806877939799358686208024704099846163878176378063338171869419073578816083815675029070441765, [33548287, 7995391, 6152191, 4209151, 1048573, 6121, 6091, 73], 33548287, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1559_2 : Segment s1559_2 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1559_3 : State := (2786603673551083802078371179827756701647625562047310249004721329143074784658063360, 1739663342117346143336498986574216052411808983450896115200602825523557872042571045, [6152191, 4209151, 1048573, 16381, 6121, 6091, 73, 61], 6152191, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1559_3 : Segment s1559_3 where
  frontier := [s1559_2]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    exact c1559_2.close Q next

private def s1559_4 : State := (80405170963712832566659240511289535060499698162527739248900550164480, 50196567457333226624391377784697132227638352099224815428561051033655, [783487, 524287, 16381, 8221, 6091, 751, 73, 61], 783487, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1559_4 : Segment s1559_4 where
  frontier := [s1559_0, s1559_1]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact c1559_0.close Q next
    · exact c1559_1.close Q next

private def s1559_5 : State := (195740959540788109383780259123021294734549710733752401920, 122200543118165160465159911238627318880115094589922797495, [16381, 8221, 6121, 6091, 751, 73, 61], 16381, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1559_5 : Segment s1559_5 where
  frontier := [s1559_3, s1559_4]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact c1559_3.close Q next
    · exact c1559_4.close Q next

private def s1559_6 : State := (40286619560847714091827565840202317254825050838178223751889413969650375608116373536658489406914560, 25150739936604203398053673933126053127876145258095073100981427535488708344141934617253751897572585, [6152191, 4194271, 1048573, 499711, 194911, 16381, 9343, 6121, 4111], 6152191, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1559_6 : Segment s1559_6 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1559_7 : State := (1849858802618080229139928912121874639841884604905026073281330464906580754201632188064826654720, 1154857786443903616439416216979009437105901808165123296948711817001781104944355422920037670435, [49217527, 24948607, 131071, 32887, 16381, 12241, 73, 61], 49217527, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1559_7 : Segment s1559_7 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1559_8 : State := (1260924682555501559003376346804564047127921970971805559880032566037446338979348306872888197120, 787189093507375694123100767733943267237649775742338694839779502067774189870416584687966988235, [33548287, 24948607, 6152191, 131071, 32887, 12241, 73, 61], 33548287, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1559_8 : Segment s1559_8 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1559_9 : State := (37585365982177736133759682366043955719228414009436355139196151113208707966837184266240, 23464360296767930181445650793852552508497670111810438930601121364789033486878676836405, [24948607, 6152191, 131071, 32887, 16381, 12241, 73, 61], 24948607, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1559_9 : Segment s1559_9 where
  frontier := [s1559_7, s1559_8]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact c1559_7.close Q next
    · exact c1559_8.close Q next

private def s1559_10 : State := (1957863206206732150569356982433227606672259373595711507376914321516967262945280, 1222284526026374626249479659306272127273013850043035263858208770254802927331915, [7995391, 194911, 131071, 32887, 16381, 12241, 751, 73], 7995391, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1559_10 : Segment s1559_10 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1559_11 : State := (5467862786015120413535148821502841438528154373779135925681760652557141947835698249640279411347694482076918087680, 3413559910952621397150126824890546430404841184395119395550781375760969012423333714288371257500173968284287990935, [49217527, 12474367, 4194271, 1048573, 499711, 32887, 16381, 12241, 73], 49217527, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1559_11 : Segment s1559_11 where
  frontier := []
  checked := by decide +kernel
  continuation := by
    simp

private def s1559_12 : State := (111095843456727863567937601854015127263769817406903002639258124718436528300155551283280204795082241474560, 69356591422251292657392697217203668733799672307694764825359497964230689860206379615301907743153652727905, [12474367, 6152191, 4194271, 1048573, 499711, 32887, 16381, 12241, 73], 12474367, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1559_12 : Segment s1559_12 where
  frontier := [s1559_11]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    exact c1559_11.close Q next

private def s1559_13 : State := (244873948169987431581760716977132279026751830753978229882526625525923840, 152873640079187450150903146488554734505543737641227960440985158856496565, [194911, 131071, 32887, 16381, 12241, 751, 73, 61], 194911, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1559_13 : Segment s1559_13 where
  frontier := [s1559_9, s1559_10]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact c1559_9.close Q next
    · exact c1559_10.close Q next

private def s1559_14 : State := (1256330796308013008854050632988898985320307783789495925764071096320, 784325359159757274606887997540183645384528003248805662281683223915, [131071, 32887, 16381, 12241, 6091, 751, 73, 61], 131071, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1559_14 : Segment s1559_14 where
  frontier := [s1559_12, s1559_13]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact c1559_12.close Q next
    · exact c1559_13.close Q next

private def s1559_15 : State := (9585043306793312140304951728736106760561430235210387617218560, 5983973259987009137085152303256888597664838165946743843273365, [32887, 16381, 12241, 6091, 751, 73, 61], 32887, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1559_15 : Segment s1559_15 where
  frontier := [s1559_14]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    exact c1559_14.close Q next

private def s1559_16 : State := (291445004463430799693047668716130709090289170372488069120, 181955583056740023020803122913518672960891481921328909395, [16381, 12241, 6091, 4111, 751, 73, 61], 16381, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1559_16 : Segment s1559_16 where
  frontier := [s1559_15]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    exact c1559_15.close Q next

private def s1559_17 : State := (13579073800773529772845494709914205795282370816901120, 8478019798846329685699069008150595553711416466858785, [9343, 8191, 6121, 6091, 4111, 751, 61], 9343, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1559_17 : Segment s1559_17 where
  frontier := [s1559_6]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    exact c1559_6.close Q next

private def s1559 : State := (28977041982839154114261855986219766251520, 18098757961705987491705036928630030583545, [6091, 4111, 3061, 751, 73, 61], 6091, 6)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private def c1559 : Segment s1559 where
  frontier := [s1559_5, s1559_16, s1559_17]
  checked := by decide +kernel
  continuation := by
    intro Q next child hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact c1559_5.close Q next
    · exact c1559_16.close Q next
    · exact c1559_17.close Q next

end TwoWindows

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1_H2_R1.H4 := by
  let Q := H4FourCases.Leads (fun _ => False)
  have next : TwoWindows.Gate Q :=
    fun s fr checked children => H4FourCases.step (Q := fun _ => False) s fr checked children
  intro p hp high rem3 large T ok balance W hm window
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl
  · refine TwoWindows.c1191.close Q next p hp high rem3 large T ok balance ?_
    change H4FourCases.MatchesPrefix (T.filter (· ≤ 751)) TwoWindows.s1191
    change T.filter (· ≤ 751) = {5,11,19,31,37,43,47,61,73,127,191,487,751} at window
    rw [window]
    unfold H4FourCases.MatchesPrefix
    decide +kernel
  · refine TwoWindows.c1559.close Q next p hp high rem3 large T ok balance ?_
    change H4FourCases.MatchesPrefix (T.filter (· ≤ 6091)) TwoWindows.s1559
    change T.filter (· ≤ 6091) = {5,11,19,31,37,43,47,61,73,127,257,383,751,1523,1531,3061,4111,6091} at window
    rw [window]
    unfold H4FourCases.MatchesPrefix
    decide +kernel
