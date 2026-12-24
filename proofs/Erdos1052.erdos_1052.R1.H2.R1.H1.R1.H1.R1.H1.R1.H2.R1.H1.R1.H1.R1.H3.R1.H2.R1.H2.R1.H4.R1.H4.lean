import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1

/-
# The branch with 47 but without 37, 103, 487 or 1951

We use the split of @PastaPastaPasta. Removing 47 leaves only
5, 7, 11 and 47 as possible factors greater than three outside the
remaining set. At most one further factor of three is available.

We use @adammcarter's path bound. A root p accounts for its entire path.
If every possible successor q has q+1 ≥ k*p, this path costs at most
(k+2)/(k*(p+1)) in reciprocal deficit. Each non-dyadic shift can use 2/u
against a divisor it consumes. Shifts above u use at most this allowance
or come from a geometric series of total cost at most 4/u. Sort the small
shifts and discard the high end until the accumulated cost could cover
the deficit. Six dyadic levels suffice per seed.
-/

open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1
namespace FortySeven

private def M : ℕ := 10^30
private def A (p : ℕ) : ℚ := 1 + 1 / (p : ℚ)

private def forceNat {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  match n with
  | 0 => f 0
  | k+1 => f (k+1)

private def screen (m p : ℕ) : Bool :=
  forceNat (Nat.gcd p m) fun d => d == 1 || d == p

private def keep (x : ℕ) : Bool := forceNat x fun p =>
  screen 15796600294037956844985091438003776785454710833130209692714649699201264972258586644950260173576675246748640065901213561299849163276439036837866835909333113485215742914915133284613259020962671395492860334236721309940270575538338769703502447851755 p &&
  cond (Nat.ble 16382 p) true (!([2,3,5,7,11,17,23,137,547,47,37,103,487,1951].contains p)) &&
  screen 1762937677870991945751561572610689358368801266630794604253839354408650123150318611900833065657356576597448267400606104184360181123390625233049927726447489876056328351348416527790492601579868903872474384436412684594076908724858244706791333936597147516413836143810250454386754743015044072504219586279481468593837156806937609250951260980235180395500614874122324111478766210541553814111825885622869814388646841322532596825305847215889194329604529666340325678042422288916052688465019447606265200830401122087316913175953742711644309690768350036564237252088706189759389168690458585536202176327240223305045366710923331347094582356166760889567836597618598262071475176478670537464788003312922800805715610250075423702087067833978643182502305846013514046100124550171755709382259839421467779953855363901552198519792586983837794058579492241055908545254129008199732877918868161720734866180723848804254788397315889991091595719120579382230509434442296981232802093881093257769697497640525895586622575085649486823144900049239089175363734745572594861857195256251732516688121252626408987739468166102873504306215782538615873864869877800721403553457902724390533018778320254075681648980937781632708810416929328972299357126058596927893154212540369647723684686798474631672293871362127151086120864552903640472995851384931823624003325331361632894545106001216453915273186908577879196760159910089919998045644318547045383118212810044834995770997192847000512059237805952441737553155859797330482847151484917291917181363844897872817130836884799627281189216620644200869442012644728772120937497444174436019919537734092776851360714000067080843184863157510286730755214700120893494715892791716522416320631457575904118407098529135832196512287660303407440658491171369612010291757450542286355151958135762490771405689843135817684589500487883615030177191373612931099220751558809813807000126018595567589327105334482661214067607417431908221440166115262062504734569151487210812441180482257541720036630885838366024864618546056784682085122048222921399035886630711778421493749356216323798629360175568973345801177692524891645283031079456438095786563019913470318434949541010203914707734188791108718580773735392206031762389824886884376538640403868998163160947578466442093808580052715991729474188740934109920095807550320329076516491598694811213501035608597170508650864044150351912954185086069558951678360916584737123114590207320339651671544638662860965045996141012642709402133495464222309316573801301521964853375451179195346223357082628378684205094271295753284187928026784990025955265819045962048965303894804439628273193356940498161663953408663906239847163579628068093876869737075234615826639964943571434642680610210546142928221968287949556522645920481643672894849159225008497227512775602143942246102816601458333086463836246532629991165249855221788518789187345063679718185986952323521918347945682500707705121658454995820080200775752099140885192115548504341645182125226259686127083880956259959129540213596243275653552504509564956453929163240839923358978123381760578303727154769100899993350433052095664149419968931133375773599119592640731313765434916353916246568184174505257341376087316675233875442082302280419709315856645707101765497628385394378558786892179612595686491765607212725004654087258482088473355821135544713917607074585007816044863909855913064253336707110425723744713161468082173804325615726281831996874808494108525112614442652279368680972295970139432239243147870983108598367187770372946547248619311503129803797165465964354880086721291126278455713053343881157307581090124330829509459333917286011970102501299203751094366772626433970175815625347793867718587128036558620939997512011438755356634661301646295689595768467392980307622495931835096018491377283050471414996653197630140477722374112385396313181327237047191698527645471235231010200081729366168033637543124996191957110102822918101620297789592516898525207775236819662255626104323404758681095328695306247930407984205292356998310020842914354270479043845406943443608021303374710781783592988362348986331673337124023942955468968630137224446904895556701659578096166292667404963509603452005000693659457116601683482540875615464491103503377545920654090133347338187133987106091468642386406355803647895530603123721190562618352808947386712751258373260916179625776817872562183418172587083673003012933781705238493479883791140981996228970885543324735489330681233280156650115960121587447462453868956939203425560939045421504282798076146804671678079369990446882659379342483005960564376687959812194125648224587840050612430639948728871200194365116423917429642604665115911782546537546503643778653376787133762498538572016719385719056919075548472815996478759853390972600897411678057183801607374698137570254286568811415639898702728066771170062120677409876099779402126844496618072921291604778024608609824544339020516957293560402752913564405665879342722950135060976787429441954903659578282352202608547748783892809580673457870044461112659250969357567784013049401367232438200623601050390147762535970443018569405549171562260102487313594194423115459750627932073762298000518661078441915207227434873282383213390704927349833241599810285956899303275187418836919787826890480727613553612646443916234315046411428768975958774767298157638623979395686029458454265105772365825569577183710965493548511860350394773744278846794263711346909919092074753886390855217602165074500275728411336377669193043566434874295287380778745814186228927776369521112129351820497006020868982519275438766197752133580465834908752134238653348613633122114415244795179838988232605722559171472089172744646266430445651031594500496418727725554993650056462037039724362507687764461629657538958417084398515626822379002817844549880180396915434459613654471960858299420873229522785956248425224241158948137776392808011589262527667875853055082302306099965590431221272534605424050627607669185659986480917429984881122899067759212061251639383469567208581619478027563457427657183088781906745959675171025781429775359926550590513634219794269535012316004247077187560426965181044459928363892753832852496205340582626074945544907757234026184603580806324357446323866100757867156631626147355020077337385114661554083017865259697328659228882980436933717082725904488035189757129110108626144885096053117297419199308001252534910509208913780317287394181590602429467166552682612142531414998538507750717129416622346793815025288116580490107764356204666584936257699760216738042262427633603434356317232174088731062380722432845775907106947455975811126984552435418943646470389413326765124874655515071064042847190836555984103854663386887519749930538639363453064539178228261647383786614248785058573535911313943302398672051203068562567235822350962070739402404437723321106429533553561505716709936463235802595109295892530798987702125876568875336572701069021956223927904805039239829731406862788875222928639146917148595457128958423077113443551547809300957145676843940725940604838225520134184000447586400944107848950038452357322370248231384177434240056839698912695626616743937302893686418057040177586606650084339406216413795218005715387498035935431616820316288608631056284240448072478279533661080996084475442209258666209948763898426082922663285008852067817041624164558361410320001607444090892421195332780404635553108960308739217516275201807313065905141554661572093510690246672844627545283717582936891628746311874743934740354297386280358642867605039287795839276295734252409205009016641085733507017547174413937756312019235977229042238919582051435601539035661346881631936529503836219429018906270727409391892475361615584937441926556683452913809133591060353764274505464699291165827566779103327712040487492027126483314572572780311217295981835120458337070134854270665161461300044040655991602634865238459704268842968515819618308871900998980540647197889127329352333499476648085939987026805417490482708571194774728019274140843831768844289361023387785890128919706370179274222119916269612774365821775299144489237446296717412070173211918871703979339364916004911623825349321902876773772166990407224856820769297502283197721849518023898396965143166409274230896583450374513612944262657186874025583316897051823570408979415917965605389045460578249620935140726284499934572957183907451380998564984293552295889642810894237112074544446314142935188121081453620368415208876099055502636422391849613040975228958620352114433303755602073290191857473909693113549019261613332345081489068734536747822365007492559129148256135191442899092838459825355335409998367748626103752475454191056001230636558102548101788143121980099459099492117262234845279625393385896229241086271761038603905597932635803041110760911061136581657599311549 p &&
  screen 891279082386883961015386297959920635944745043298515790611499498832025382430564338955107812632494281014018208865272964922226270462318842311988111213301864363573283153096079850085304323309599502707049766765 p &&
  screen 59453006278055 p &&
  screen 96114787 p &&
  screen 43 p

private def mult (j p : ℕ) : ℕ :=
  cond (keep (2*p-1)) 2 <| cond (keep (4*p-1)) 4 <| cond (j == 0)
    (cond (keep (8*p-1)) 8 10) 6

private def fee (j u n : ℕ) : ℕ :=
  forceNat (mult j (n-1)) fun k =>
  (k+2)*M/(k*n)+1 - cond (n == 1 <<< n.log2) 0 (2*M/u)

private def layer (u n : ℕ) (r l : List ℕ) :=
  cond (Nat.ble n u) (cond (keep (n-1)) (n :: r) r) l

-- Once n is the first shift above lo, the cutoff is below 64*n.
-- When the base is coprime to three, only one exponent parity survives.
private def emit (lo u v : ℕ) (l : List ℕ) : List ℕ :=
  forceNat (v <<< (cond (Nat.ble v lo) (Nat.log2 (lo/v) + 1) 0)) fun n =>
  forceNat (n%3) fun r => cond (r == 0)
    (layer u n (layer u (2*n) (layer u (4*n) (layer u (8*n) (layer u (16*n) (layer u (32*n) l l) l) l) l) l) l)
    (cond (r == 1)
      (layer u (2*n) (layer u (8*n) (layer u (32*n) l l) l) l)
      (layer u n (layer u (4*n) (layer u (16*n) l l) l) l))

private def walk (j lo u : ℕ) : List ℕ → ℕ → List ℕ → List ℕ
  | [], v, l => emit lo u v (cond (j == 0) l
      (emit lo u (3*v) (cond (j == 1) l
        (emit lo u (9*v) (cond (j == 2) l (emit lo u (27*v) l))))))
  | h :: H, v, l =>
    walk j lo u H v (cond (Nat.ble (h*v) u) (walk j lo u H (h*v) l) l)

private def roots (j lo u : ℕ) (H : List ℕ) := walk j lo u H 2 []

private def place (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => cond (Nat.ble y x) (x :: y :: ys) (y :: place x ys)

private def decreasing : List ℕ → List ℕ
  | [] => []
  | x :: xs => place x (decreasing xs)

private def discard (j u : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | g, n :: ns => forceNat (fee j u n) fun d =>
    cond (Nat.ble g d) (n :: ns) (discard j u (g-d) ns)

private def tail (j u : ℕ) (H : List ℕ) : ℕ := 2 + (2*(H.length+j) + 4)*M/u

private def nextH (H : List ℕ) (n : ℕ) : List ℕ := (n-1) :: H.filter (fun h => n % h != 0)

private def left (j n : ℕ) : ℕ :=
  if n % 27 = 0 then j-3 else if n % 9 = 0 then j-2 else if n % 3 = 0 then j-1 else j

private abbrev Entry := ℕ × ℕ × ℕ × ℕ × List ℕ

private def scan (cuts : List Entry) : ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => false
  | k+1, H, j, lo, a, b =>
    forceNat a fun a => forceNat b fun b =>
    forceNat (62*b/a) fun u => forceNat (max lo (b/a)) fun x =>
    let l := roots j x u H
    forceNat (a*M/b) fun g => forceNat (tail j u H) fun t =>
    (Nat.ble 1 u && Nat.ble (u+1) (2^68) && Nat.ble (t+1) g) &&
      (discard j u (g-t) (decreasing l)).all fun n =>
      (cuts.contains (n, a*n-b, b*(n-1), left j n, nextH H n) ||
        scan cuts k (nextH H n) (left j n) n (a*n-b) (b*(n-1)))

private lemma forceNat_eq {α : Type} (n : ℕ) (f : ℕ → α) : forceNat n f = f n := by
  cases n <;> rfl

private lemma mem_place (x y : ℕ) (l : List ℕ) : y ∈ place x l ↔ y = x ∨ y ∈ l := by
  induction l with
  | nil => simp [place]
  | cons n l ih =>
    rw [place]
    cases Nat.ble n x <;> simp [ih]
    tauto

private lemma mem_decreasing (y : ℕ) (l : List ℕ) : y ∈ decreasing l ↔ y ∈ l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [decreasing,mem_place,ih]

private lemma place_sorted (x : ℕ) {l : List ℕ} (h : l.Pairwise (· ≥ ·)) :
    (place x l).Pairwise (· ≥ ·) := by
  induction l with
  | nil => simp [place]
  | cons y l ih =>
    rw [place]
    obtain ⟨ge,sorted⟩ := List.pairwise_cons.mp h
    by_cases le : y ≤ x
    · rw [Nat.ble_eq.mpr le,cond_true]
      refine List.pairwise_cons.mpr ⟨?_,h⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | mem
      · exact le
      · exact le_trans (ge z mem) le
    · rw [Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp le),cond_false]
      refine List.pairwise_cons.mpr ⟨?_,ih sorted⟩
      intro z hz
      rcases (mem_place _ _ _).mp hz with rfl|mem
      · exact le_of_not_ge le
      · exact ge z mem

private lemma sorted_decreasing (l : List ℕ) : (decreasing l).Pairwise (· ≥ ·) := by
  induction l with
  | nil => simp [decreasing]
  | cons x l ih => exact place_sorted x ih

private lemma discard_mem {n j u g : ℕ} {l : List ℕ} (order : l.Pairwise (· ≥ ·)) (mem : n ∈ l)
    (ge : g ≤ ((l.filter (fun x => n ≤ x)).map (fee j u)).sum) : n ∈ discard j u g l := by
  induction l generalizing g with
  | nil => simp at mem
  | cons x l ih =>
    obtain ⟨bound,sorted⟩ := List.pairwise_cons.mp order
    have nx : n ≤ x := (List.mem_cons.mp mem).elim (fun e => e.le) (bound n)
    rw [discard,forceNat_eq]
    by_cases done : g ≤ fee j u x
    · rw [Nat.ble_eq.mpr done,cond_true]
      exact mem
    rw [Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp done),cond_false]
    simp [nx] at ge
    apply ih sorted _ (by omega)
    by_contra no
    have e := (List.mem_cons.mp mem).resolve_right no
    have empty : (l.filter fun y => n ≤ y) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro y hy
      obtain ⟨my,le⟩ := List.mem_filter.mp hy
      have yn := bound y my
      have : n = y := le_antisymm (of_decide_eq_true le) (e.symm ▸ yn)
      exact no (this.symm ▸ my)
    simp [empty] at ge
    exact done ge

private lemma screen_ok (m : ℕ) {p : ℕ} (hp : p.Prime) : screen m p = true := by
  simpa [screen,forceNat_eq] using hp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left p m)

private lemma keep_ok {p : ℕ} (hp : p.Prime) (out : p ∉ ({2,3,5,7,11,17,23,137,547,47,37,103,487,1951} : Finset ℕ)) :
    keep p = true := by
  simp at out
  have no : ([2,3,5,7,11,17,23,137,547,47,37,103,487,1951] : List ℕ).contains p = false := by simpa using out
  simp only [keep,forceNat_eq,screen_ok _ hp,no]
  simp

private lemma mem_layer {u n x : ℕ} {r l : List ℕ} :
    x ∈ layer u n r l ↔ (n ≤ u ∧ ((x = n ∧ keep (x-1) = true) ∨ x ∈ r)) ∨
      (¬n ≤ u ∧ x ∈ l) := by
  by_cases le : n ≤ u
  · simp only [layer,Nat.ble_eq.mpr le,cond_true,le,not_true_eq_false,false_and,or_false,true_and]
    by_cases eq : x = n
    · subst n; cases keep (x-1) <;> simp
    · cases keep (n-1) <;> simp [eq]
  · simp [layer,Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp le),le]

private lemma layer_old {x : ℕ} {r l : List ℕ} {u n : ℕ} (h : x ∈ l) (a : x ∈ r) :
    x ∈ layer u n r l := by
  rw [mem_layer]
  by_cases le : n ≤ u
  · exact Or.inl ⟨le,Or.inr a⟩
  · exact Or.inr ⟨le,h⟩

private lemma emit_old {x : ℕ} {l : List ℕ} (h : x ∈ l) (lo u v : ℕ) : x ∈ emit lo u v l := by
  simp only [emit,forceNat_eq,cond_eq_ite]
  split_ifs <;> (repeat' apply layer_old h) <;> exact h

set_option maxHeartbeats 1500000 in
private lemma emit_new {x i v lo u : ℕ} (l : List ℕ)
    (e : x = 2^i * v) (lt : lo < x) (le : x ≤ u) (small : u < 64 * (lo+1))
    (allowed : keep (x-1) = true) (res : x%3 ≠ 1) : x ∈ emit lo u v l := by
  have pos : 0 < v := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at e; omega)
  let r := cond (Nat.ble v lo) (Nat.log2 (lo/v)+1) 0
  have rv : r ≤ i := by
    unfold r
    by_cases le : v ≤ lo
    · rw [Nat.ble_eq.mpr le,cond_true]
      exact (Nat.log2_lt (Nat.div_pos le pos).ne').mpr ((Nat.div_lt_iff_lt_mul pos).mpr (lt.trans_eq e))
    · rw [Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp le),cond_false]
      omega
  let n := v <<< r
  have high : lo < n := by
    unfold n r
    by_cases le : v ≤ lo
    · rw [Nat.ble_eq.mpr le,cond_true,Nat.shiftLeft_eq,mul_comm]
      exact (Nat.div_lt_iff_lt_mul pos).mp ((Nat.log2_lt (Nat.div_pos le pos).ne').mp (by omega))
    · rw [Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp le),cond_false,Nat.shiftLeft_zero]
      omega
  have rep : x = 2^(i-r) * n := by
    rw [show n = v <<< r from rfl,Nat.shiftLeft_eq,mul_comm v,← mul_assoc,← pow_add,Nat.sub_add_cancel rv,e]
  have cap : i-r ≤ 5 := by
    by_contra! bad
    have : 2^6*n ≤ x := by rw [rep]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) bad)
    omega
  rw [emit,forceNat_eq,forceNat_eq]
  generalize hn : v <<< (cond (Nat.ble v lo) (Nat.log2 (lo/v)+1) 0) = y
  change n = y at hn
  subst y
  simp only [cond_eq_ite,beq_iff_eq]
  split_ifs <;> simp only [mem_layer,allowed,and_true] <;>
    interval_cases i-r <;> norm_num at rep <;> omega

private lemma walk_old {x : ℕ} {l : List ℕ} (mem : x ∈ l) (j lo u : ℕ) (H : List ℕ) (v : ℕ) :
    x ∈ walk j lo u H v l := by
  induction H generalizing v l with
  | nil =>
    rw [walk]
    apply emit_old
    cases (j == 0) <;> simp only [cond_true,cond_false]
    · apply emit_old
      cases (j == 1) <;> simp only [cond_true,cond_false]
      · apply emit_old
        cases (j == 2) <;> simp only [cond_true,cond_false]
        · exact emit_old mem _ _ _
        · exact mem
      · exact mem
    · exact mem
  | cons h H ih =>
    rw [walk]
    apply ih
    cases Nat.ble (h*v) u <;> simp only [cond_false,cond_true]
    · exact mem
    · exact ih mem _

private lemma walk_new {j lo u x : ℕ} {H : List ℕ} (cap : j ≤ 3)
    (good : ∀ h ∈ H, Nat.Prime h) (lt : lo < x) (le : x ≤ u) (small : u < 64 * (lo+1))
    (allowed : keep (x-1) = true) (res : x%3 ≠ 1) (l : List ℕ) {b v i : ℕ}
    (rep : x = 2^i * (b*v)) (dv : v ∣ 3^j * H.prod) : x ∈ walk j lo u H b l := by
  induction H generalizing v b l with
  | nil =>
    simp only [List.prod_nil,mul_one] at dv
    obtain ⟨k,le',rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp dv
    rw [walk]
    by_cases zero : k = 0
    · apply emit_new _ (i := i) _ lt le small allowed res
      simpa [zero] using rep
    · rw [show (j == 0) = false by simp; omega,cond_false]
      apply emit_old
      by_cases one : k = 1
      · apply emit_new _ (i := i) _ lt le small allowed res
        simpa [one,mul_comm b] using rep
      · rw [show (j == 1) = false by simp; omega,cond_false]
        apply emit_old
        by_cases two : k = 2
        · apply emit_new _ (i := i) _ lt le small allowed res
          rw [two,show (3:ℕ)^2 = 9 by decide,mul_comm b] at rep
          exact rep
        · have three : k = 3 := by omega
          rw [show (j == 2) = false by simp; omega,cond_false]
          apply emit_old
          apply emit_new _ (i := i) _ lt le small allowed res
          rw [three,show (3:ℕ)^3 = 27 by decide,mul_comm b] at rep
          exact rep
  | cons h H ih =>
    have ph := good h (by simp)
    have tg : ∀ q ∈ H, Nat.Prime q := fun q hq => good q (by simp [hq])
    have dv' : v ∣ h * (3^j * H.prod) := by
      simpa only [List.prod_cons,mul_left_comm (3^j) h] using dv
    rw [walk]
    by_cases d : h ∣ v
    · obtain ⟨w,rfl⟩ := d
      have e : x = 2^i * (h*b*w) := by rw [rep]; ring
      have hi : h*b ≤ u := le_trans (Nat.le_of_dvd (by omega : 0 < x)
        (show h*b ∣ x by rw [e]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _)) le
      rw [Nat.ble_eq.mpr hi,cond_true]
      exact walk_old (ih tg l e (Nat.dvd_of_mul_dvd_mul_left ph.pos dv')) _ _ _ _ _
    · exact ih tg _ rep ((ph.coprime_iff_not_dvd.mpr d).symm.dvd_of_dvd_mul_left dv')

private def Supported (j : ℕ) (H : List ℕ) (n : ℕ) : Prop :=
  n.factorization 3 ≤ j ∧
  ∀ c : ℕ, c.Prime → c ∣ n → c = 2 ∨ c = 3 ∨ (c ∈ H ∧ ¬c^2 ∣ n)

private lemma odd_part {j n : ℕ} {H : List ℕ}
    (hn : 0 < n) (even : 2 ∣ n)
    (supp : Supported j H n) :
    ∃ v, v ∣ 3^j * H.prod ∧ ∃ i : ℕ, n = 2^i * (2*v) := by
  obtain ⟨k,v,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have dv : v ∣ n := eq ▸ dvd_mul_left _ _
  have seed : v ∣ 3^j * H.prod := by
    refine (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr ?_
    intro p i hp hi
    by_cases h0 : i = 0
    · simp [h0]
    have pi : p ∣ v := dvd_trans (dvd_pow_self p h0) hi
    rcases supp.2 p hp (dvd_trans pi dv) with rfl | rfl | ⟨mem,ns⟩
    · exact (odd.not_two_dvd_nat pi).elim
    · have small := ((hp.pow_dvd_iff_le_factorization hn.ne').mp (dvd_trans hi dv)).trans supp.1
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ small) _
    · have small : i = 1 := by
        by_contra bad
        exact ns (dvd_trans (pow_dvd_pow p (by omega : 2 ≤ i)) (dvd_trans hi dv))
      rw [small,pow_one]
      exact dvd_mul_of_dvd_right (List.dvd_prod mem) _
  refine ⟨v,seed,?_⟩
  cases k with
  | zero => simp only [pow_zero,one_mul] at eq; exact (odd.not_two_dvd_nat (eq ▸ even)).elim
  | succ i => exact ⟨i,by rw [eq,pow_succ,mul_assoc]⟩

private lemma root_mem {lo u j p : ℕ} {H : List ℕ}
    (cap : j ≤ 3) (good : ∀ h ∈ H, Nat.Prime h)
    (hp : p.Prime) (p3 : 3 < p) (out : p ∉ ({2,3,5,7,11,17,23,137,547,47,37,103,487,1951} : Finset ℕ))
    (even : 2 ∣ p+1) (supp : Supported j H (p+1))
    (lt : lo < p+1) (le : p+1 ≤ u) (small : u < 64 * (lo+1)) :
    p+1 ∈ roots j lo u H := by
  obtain ⟨v,hv,i,e⟩ := odd_part (by omega) even supp
  have res : (p+1)%3 ≠ 1 := by
    intro h
    have d : 3 ∣ p := by omega
    rcases (Nat.dvd_prime hp).mp d with e|e <;> omega
  exact walk_new cap good lt le small (by simpa using keep_ok hp out) res [] e hv

private def W (n : ℕ) : ℚ := 2 / (n : ℚ)

private structure State (j : ℕ) (H : List ℕ) (lo a b : ℕ) (P : Finset ℕ) : Prop where
  cap : j ≤ 3
  ternary : ∑ p ∈ P, (p+1).factorization 3 ≤ j
  good : ∀ h ∈ H, Nat.Prime h
  simple : ∀ p ∈ P, Nat.Prime p ∧ p ≠ 2 ∧ lo < p+1
  support : ∀ p ∈ P, ∀ c : ℕ, Nat.Prime c → c ∣ p+1 →
    c = 2 ∨ c = 3 ∨ ((c ∈ P ∨ c ∈ H) ∧ ¬c^2 ∣ p+1)
  unique : ∀ p ∈ P, ∀ q ∈ P, ∀ c : ℕ, (c ∈ P ∨ c ∈ H) → c ∣ p+1 → c ∣ q+1 → p = q
  high : ∀ h, h ∈ P ∨ h ∈ H → 3 < h
  pos : 0 < a ∧ a < b
  small : (1 - (a : ℚ) / b) * (∏ p ∈ P, A p) < 1
  big : 1 ≤ (1 + 1 / (M : ℚ)) * (1 - (a : ℚ) / b) * (∏ p ∈ P, A p)

variable {j lo a b : ℕ} {H : List ℕ} {P : Finset ℕ}

private lemma State.even (s : State j H lo a b P) {p : ℕ} (hp : p ∈ P) : 2 ∣ p+1 := by
  obtain ⟨k,h⟩ := (s.simple p hp).1.odd_of_ne_two (s.simple p hp).2.1
  exact ⟨k+1, by omega⟩

private lemma State.lower (s : State j H lo a b P) {p : ℕ} (hp : p ∈ P) :
    max lo (b/a) < p+1 := by
  obtain ⟨ap,ab⟩ := s.pos
  have bp : 0 < b := by omega
  have pp := (s.simple p hp).1.pos
  have aq : (a : ℚ) < b := by exact_mod_cast ab
  have non : 0 ≤ 1 - (a : ℚ) / b := sub_nonneg.mpr ((div_le_one (by positivity)).mpr aq.le)
  have h : (1 - (a : ℚ) / b) * A p < 1 := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ non) s.small
    rw [← prod_singleton A p]
    exact prod_le_prod_of_subset_of_one_le (singleton_subset_iff.mpr hp)
      (fun _ _ => by unfold A; positivity) (fun q _ _ => le_add_of_nonneg_right (by positivity))
  unfold A at h
  field_simp at h
  refine max_lt (s.simple p hp).2.2 ((Nat.div_lt_iff_lt_mul ap).mpr ?_)
  have : (b : ℚ) < ((p : ℚ)+1)*a := by nlinarith
  exact_mod_cast this

private lemma State.remove (s : State j H lo a b P) {p : ℕ} (hp : p ∈ P)
    (first : ∀ q ∈ P, p ≤ q) :
    State (left j (p+1)) (nextH H (p+1)) (p+1) (a*(p+1)-b) (b*(p+1-1)) (P.erase p) := by
  obtain ⟨ap,ab⟩ := s.pos
  have bp : 0 < b := by omega
  have pp := (s.simple p hp).1.pos
  have gt : b < a*(p+1) := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul ap).mp (lt_of_le_of_lt (le_max_right _ _) (s.lower hp))
  have eq : 1 - (↑(a*(p+1)-b) : ℚ) / ↑(b*(p+1-1)) = (1 - (a : ℚ)/b) * A p := by
    rw [Nat.add_sub_cancel,Nat.cast_sub gt.le]
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,A]
    field_simp
    ring
  have cross : (1 - (↑(a*(p+1)-b) : ℚ) / ↑(b*(p+1-1))) * (∏ q ∈ P.erase p, A q) =
      (1 - (a : ℚ)/b) * (∏ q ∈ P, A q) := by rw [eq,mul_assoc,mul_prod_erase _ _ hp]
  constructor
  · have := s.cap
    unfold left
    split_ifs <;> omega
  · have t := s.ternary
    rw [← add_sum_erase P _ hp] at t
    have := s.cap
    unfold left
    split_ifs with full nine three
    · have div : 3^3 ∣ p+1 := Nat.dvd_of_mod_eq_zero full
      have ge := (Nat.prime_three.pow_dvd_iff_le_factorization (by omega : p+1 ≠ 0)).mp div
      omega
    · have div : 3^2 ∣ p+1 := Nat.dvd_of_mod_eq_zero nine
      have ge := ((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization (by omega : p+1 ≠ 0)).mp div
      omega
    · have div : 3 ∣ p+1 := Nat.dvd_of_mod_eq_zero three
      have ge := (by decide : Nat.Prime 3).factorization_pos_of_dvd (by omega : p+1 ≠ 0) div
      omega
    · omega
  · intro h hh
    simp only [nextH,Nat.add_sub_cancel,List.mem_cons,List.mem_filter] at hh
    rcases hh with rfl|⟨mem,_⟩
    · exact (s.simple _ hp).1
    · exact s.good _ mem
  · intro q hq
    obtain ⟨ne,mem⟩ := mem_erase.mp hq
    obtain ⟨pr,n2,_⟩ := s.simple q mem
    exact ⟨pr,n2,by have := first q mem; omega⟩
  · intro q hq c pc d
    obtain ⟨ne,mem⟩ := mem_erase.mp hq
    rcases s.support q mem c pc d with h|h|⟨hc,ns⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    refine Or.inr (Or.inr ⟨?_,ns⟩)
    by_cases e : c = p
    · exact Or.inr (by simp [nextH,e])
    rcases hc with h|h
    · exact Or.inl (mem_erase.mpr ⟨e,h⟩)
    · have notdv : ¬ c ∣ p+1 := fun dv => ne (s.unique _ mem _ hp c (Or.inr h) d dv)
      exact Or.inr (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨h,by simpa [Nat.dvd_iff_mod_eq_zero] using notdv⟩))
  · intro q hq r hr c hc
    refine s.unique _ (mem_of_mem_erase hq) _ (mem_of_mem_erase hr) c ?_
    rcases hc with h|h
    · exact Or.inl (mem_of_mem_erase h)
    · simp only [nextH,Nat.add_sub_cancel,List.mem_cons,List.mem_filter] at h
      rcases h with rfl|⟨h,_⟩
      · exact Or.inl hp
      · exact Or.inr h
  · intro h hh
    apply s.high
    rcases hh with x | y
    · exact Or.inl (mem_of_mem_erase x)
    · simp only [nextH,Nat.add_sub_cancel,List.mem_cons,List.mem_filter] at y
      rcases y with rfl | ⟨mem,_⟩
      · exact Or.inl hp
      · exact Or.inr mem
  · rw [Nat.add_sub_cancel]
    have := Nat.mul_lt_mul_of_pos_right ab (show 0 < p+1 by omega)
    rw [Nat.mul_add b,Nat.mul_one] at this
    omega
  · rw [cross]; exact s.small
  · rw [mul_assoc,cross,← mul_assoc]; exact s.big

private lemma State.step (s : State j H lo a b P) {p c : ℕ} (hp : p ∈ P) (hc : c ∈ P)
    (d : c ∣ p+1) : 2*c ≤ p+1 := by
  have odd := (s.simple c hc).1.odd_of_ne_two (s.simple c hc).2.1
  have both := (Nat.prime_two.coprime_iff_not_dvd.mpr odd.not_two_dvd_nat).mul_dvd_of_dvd_of_dvd
    (s.even hp) d
  exact Nat.le_of_dvd (by omega) both

private lemma State.root (s : State j H lo a b P) {p : ℕ} (hp : p ∈ P)
    (none : ∀ c ∈ P, ¬c ∣ p+1) : Supported j H (p+1) := by
  refine ⟨(single_le_sum (f := fun x : ℕ => (x+1).factorization 3) (fun _ _ => Nat.zero_le _) hp).trans s.ternary,?_⟩
  intro c pc d
  rcases s.support p hp c pc d with h|h|⟨h,ns⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨h.resolve_left (fun e => none c e d),ns⟩)

private lemma mult_ge (j p : ℕ) : 2 ≤ mult j p := by
  simp only [mult,cond_eq_ite]
  split_ifs <;> decide

private lemma State.successor (s : State j H lo a b P) {p c : ℕ} (hp : p ∈ P) (hc : c ∈ P)
    (out : p ∉ ({2,3,5,7,11,17,23,137,547,47,37,103,487,1951} : Finset ℕ))
    (d : c ∣ p+1) : mult j c * c ≤ p+1 := by
  have odd := (s.simple c hc).1.odd_of_ne_two (s.simple c hc).2.1
  obtain ⟨v,eq⟩ := (Nat.prime_two.coprime_iff_not_dvd.mpr odd.not_two_dvd_nat).mul_dvd_of_dvd_of_dvd
    (s.even hp) d
  rw [eq,mul_right_comm]
  apply Nat.mul_le_mul_right
  have live : keep (2*v*c-1) = true := by
    rw [mul_right_comm,← eq,Nat.add_sub_cancel]
    exact keep_ok (s.simple p hp).1 out
  have pos : 0 < v := by by_contra! h; rw [show v = 0 by omega,mul_zero] at eq; omega
  have rule : j = 0 → v < 5 → v = 1 ∨ v = 2 ∨ v = 4 := by
    intro z small
    have miss (t : ℕ) (pr : t.Prime) (lt : 2 < t) (le : t ≤ 3) : ¬t ∣ v := by
      intro dv
      have dp : t ∣ p+1 := eq.symm ▸ dvd_mul_of_dvd_right dv _
      rcases s.support p hp t pr dp with rfl | rfl | ⟨h,_⟩
      · omega
      · have := (single_le_sum (f := fun x : ℕ => (x+1).factorization 3)
          (fun _ _ => Nat.zero_le _) hp).trans s.ternary
        have := pr.factorization_pos_of_dvd (by omega : p+1 ≠ 0) dp
        omega
      · have := s.high t h; omega
    have h3 := miss 3 (by decide) (by decide) (by decide)
    omega
  by_cases h : v = 1 ∨ v = 2 ∨ v = 4
  · rcases h with rfl|rfl|rfl <;> norm_num at live <;>
      simp only [mult,cond_eq_ite,live] <;> split_ifs <;> omega
  · simp only [mult,cond_eq_ite,beq_iff_eq]
    split_ifs <;> omega

private def loss (j n : ℕ) : ℚ :=
  let k : ℚ := mult j (n-1)
  (k+2)/(k*n)

private def weight (j p : ℕ) : ℚ := (1 - loss j (p+1))⁻¹

private lemma le_W (j n : ℕ) (hn : 0 < n) : loss j n ≤ W n := by
  have big : (2 : ℚ) ≤ mult j (n-1) := by exact_mod_cast mult_ge _ _
  have kp : (0 : ℚ) < mult j (n-1) := by linarith
  simp only [loss,W]
  field_simp
  linarith

private lemma weight_pos (j p : ℕ) (hp : 2 ≤ p) : 0 < 1 - loss j (p+1) := by
  have small := le_W j (p+1) (by omega)
  have h : W (p+1) < 1 := by
    rw [W,div_lt_one (by positivity)]
    exact_mod_cast show 2 < p+1 by omega
  linarith

private lemma le_weight (j p : ℕ) (hp : 2 ≤ p) : A p ≤ weight j p := by
  have pos : 0 < p := by omega
  rw [weight,le_inv_comm₀ (by unfold A; positivity) (weight_pos j p hp)]
  have eq : (A p)⁻¹ = 1 - 1 / ((p : ℚ)+1) := by unfold A; field_simp; ring
  rw [eq]
  have kp : (0 : ℚ) < mult j p := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (mult_ge _ _)
  simp only [loss,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  apply sub_le_sub_left
  field_simp
  linarith

private lemma weight_step {p c : ℕ} (hp : 2 ≤ p) (hc : 2 ≤ c) (step : mult j c * c ≤ p+1) :
    A c * weight j p ≤ weight j c := by
  have hp' : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
  have hc' : (0 : ℚ) < c := by exact_mod_cast (show 0 < c by omega)
  have kp : (0 : ℚ) < mult j c := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (mult_ge _ _)
  rw [weight,weight,← div_eq_mul_inv,div_le_iff₀ (weight_pos j p hp),inv_mul_eq_div,
    le_div_iff₀ (weight_pos j c hc)]
  have eq : A c * (1 - loss j (c+1)) = 1 - 2 / ((mult j c : ℚ) * c) := by
    simp only [A,loss,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    field_simp
    ring
  rw [eq]
  refine sub_le_sub_left ((le_W j (p+1) (by omega)).trans ?_) _
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast step)

private lemma path_loss (j : ℕ) (Q : Finset ℕ) (high : ∀ q ∈ Q, 2 ≤ q) :
    1 - (∑ q ∈ Q, loss j (q+1)) ≤ (∏ q ∈ Q, weight j q)⁻¹ := by
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert p Q np ih =>
    specialize ih (fun q hq => high q (mem_insert_of_mem hq))
    have hp := high p (mem_insert_self p Q)
    have eq : (weight j p)⁻¹ = 1 - loss j (p+1) := inv_inv _
    have pos := (weight_pos j p hp).le
    rw [sum_insert np,prod_insert np,mul_inv,eq]
    have nn : 0 ≤ ∑ q ∈ Q, loss j (q+1) := sum_nonneg (fun _ _ => by unfold loss; dsimp only; positivity)
    have pn : 0 ≤ loss j (p+1) := by unfold loss; dsimp only; positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih pos)
    nlinarith [mul_nonneg pn nn]

private lemma State.total_loss (s : State j H lo a b P)
    (out : ∀ p ∈ P, p ∉ ({2,3,5,7,11,17,23,137,547,47,37,103,487,1951} : Finset ℕ)) :
    ∃ T : Finset ℕ,
      (∀ n ∈ T, ∃ p ∈ P, n = p+1 ∧ Supported j H n) ∧
      (a : ℚ) / b ≤ 1 / (M : ℚ) + ∑ n ∈ T, loss j n := by
  classical
  have choose : ∀ p : ℕ, ∃ c : ℕ, (c ∈ P → c ∣ p+1) ∧ (c ∉ P → ∀ d ∈ P, ¬d ∣ p+1) := by
    intro p
    by_cases h : ∃ c ∈ P, c ∣ p+1
    · obtain ⟨c,hc,d⟩ := h
      exact ⟨c,fun _ => d,fun e => (e hc).elim⟩
    · exact ⟨2,fun h2 => ((s.simple _ h2).2.1 rfl).elim,fun _ d hd e => h ⟨d,hd,e⟩⟩
  choose f hf using choose
  let Q := P.filter fun p => f p ∉ P
  have high : ∀ p ∈ P, 2 ≤ p := fun p h => (s.simple p h).1.two_le
  have path : (∏ p ∈ P, A p) ≤ ∏ q ∈ Q, weight j q := by
    refine path_bound f (weight j) P.card P rfl (fun p hp => (s.simple p hp).1.pos) ?_ ?_
      (fun p hp => le_weight j p (high p hp)) ?_
    · intro p hp h
      have := s.step hp h ((hf p).1 h)
      have := high (f p) h
      omega
    · intro p hp q hq h e
      apply s.unique _ hp _ hq (f p) (Or.inl h) ((hf p).1 h)
      rw [e] at h ⊢
      exact (hf q).1 h
    · intro p hp h
      exact weight_step (high p hp) (high _ h) (s.successor hp h (out p hp) ((hf p).1 h))
  refine ⟨Q.image (· + 1),?_,?_⟩
  · intro n hn
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    obtain ⟨mem,out⟩ := mem_filter.mp hp
    exact ⟨p,mem,rfl,s.root mem ((hf p).2 out)⟩
  · rw [sum_image (fun x _ y _ e => Nat.add_right_cancel e)]
    have ge := path_loss j Q (fun q h => high _ (mem_filter.mp h).1)
    obtain ⟨ap,ab⟩ := s.pos
    have bp : 0 < b := by omega
    have mp : 0 < M := by decide
    have non : 0 ≤ 1 - (a : ℚ) / b := sub_nonneg.mpr ((div_le_one (by positivity)).mpr
      (by exact_mod_cast ab.le))
    have bpq : 0 < ∏ q ∈ Q, weight j q := by
      apply prod_pos
      intro q hq
      exact inv_pos.mpr (weight_pos j q (high q (mem_filter.mp hq).1))
    have loss : (∏ q ∈ Q, weight j q)⁻¹ ≤ (1 + 1 / (M : ℚ)) * (1 - (a : ℚ) / b) := by
      rw [inv_eq_one_div,div_le_iff₀ bpq]
      exact s.big.trans (mul_le_mul_of_nonneg_left path (mul_nonneg (by positivity) non))
    have nn : 0 ≤ (1 / (M : ℚ)) * ((a : ℚ) / b) := by positivity
    linarith

private lemma roundup {n d : ℕ} (hd : 0 < d) :
    (n : ℚ) / d ≤ ((↑(n/d+1) : ℚ)) := by
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast (show n ≤ (n/d+1)*d by rw [mul_comm]; exact (Nat.lt_mul_div_succ n hd).le)

private lemma dyad_sum {v u : ℕ} (hu : 0 < u) (T : Finset ℕ) (le : ∀ n ∈ T, u ≤ n)
    (form : ∀ n ∈ T, ∃ i : ℕ, n = 2^i * v) : ∑ n ∈ T, W n ≤ 4 / (u : ℚ) := by
  induction T using Finset.induction_on_min generalizing u with
  | empty => simp; positivity
  | insert n T lt ih =>
    have hn := le n (mem_insert_self n T)
    have pos : 0 < n := by omega
    obtain ⟨i,hi⟩ := form n (mem_insert_self n T)
    have next : ∀ m ∈ T, 2*n ≤ m := by
      intro m hm
      obtain ⟨j,hj⟩ := form m (mem_insert_of_mem hm)
      have big : i+1 ≤ j := by
        by_contra! bad
        apply (not_le_of_gt (lt m hm))
        rw [hi,hj]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
      rw [hi,hj,← mul_assoc,← pow_succ']
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) big)
    have key := ih (by omega : 0 < 2*n) next (fun m hm => form _ (mem_insert_of_mem hm))
    rw [sum_insert (fun h => (lt_irrefl n) (lt n h))]
    refine le_trans (add_le_add_right key _) (le_trans (b := 4/(n : ℚ)) ?_ ?_)
    · simp only [W,Nat.cast_mul,Nat.cast_ofNat]; exact le_of_eq (by ring)
    · exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast hn)

private def debit (u n : ℕ) : ℚ :=
  if n = 1 <<< n.log2 then (if u < n then W n else 0) else 2 / (u : ℚ)

private lemma credit_sum (s : State j H lo a b P) {T : Finset ℕ}
    (prop : ∀ n ∈ T, ∃ p ∈ P, n = p+1 ∧ Supported j H n) {u : ℕ} (hu : 0 < u) :
    ∑ n ∈ T, debit u n ≤ (2*((H.length : ℚ)+j) + 4) / (u : ℚ) := by
  classical
  let X := T.filter fun n => n ≠ 1 <<< n.log2
  let F := X.filter fun n => ∃ h ∈ H, h ∣ n
  let G := X.filter fun n => ¬∃ h ∈ H, h ∣ n
  have sub : X ⊆ T := filter_subset _ _
  have first : F.card ≤ H.length := by
    have ok : ∀ n ∈ F, ∃ h ∈ H, h ∣ n := fun _ hn => (mem_filter.mp hn).2
    choose! f mem dv using ok
    refine le_trans (card_le_card_of_injOn f (t := H.toFinset) ?_ ?_) (List.toFinset_card_le _)
    · exact fun x hx => List.mem_toFinset.mpr (mem _ hx)
    · intro x hx y hy e
      obtain ⟨p,hp,px,_⟩ := prop x (sub (mem_filter.mp hx).1)
      obtain ⟨q,hq,qy,_⟩ := prop y (sub (mem_filter.mp hy).1)
      subst x y
      exact congrArg (· + 1) (s.unique p hp q hq (f _) (Or.inr (mem _ hx)) (dv _ hx) (e.symm ▸ dv _ hy))
  have second : G.card ≤ j := by
    have div : ∀ n ∈ G, 3 ∣ n := by
      intro n hn
      obtain ⟨mem,no⟩ := mem_filter.mp hn
      obtain ⟨p,hp,rfl,supp⟩ := prop n (sub mem)
      by_contra fail
      have pure : Supported 0 [] (p+1) := by
        refine ⟨by rw [Nat.factorization_eq_zero_of_not_dvd fail],?_⟩
        intro c pc d
        rcases supp.2 c pc d with h | rfl | ⟨h,_⟩
        · exact Or.inl h
        · exact (fail d).elim
        · exact (no ⟨c,h,d⟩).elim
      obtain ⟨v,hv,i,eq⟩ := odd_part (by omega) (s.even hp) pure
      simp at hv
      subst v
      rw [mul_one,← pow_succ] at eq
      have bad := (mem_filter.mp mem).2
      exact bad (by rw [eq,Nat.shiftLeft_eq,one_mul,Nat.log2_two_pow])
    let D := P.filter fun p => 3 ∣ p+1
    have card : G.card ≤ D.card := by
      refine card_le_card_of_injOn (fun n => n-1) ?_ ?_
      · intro n hn
        obtain ⟨p,hp,rfl,_⟩ := prop n (sub (mem_filter.mp hn).1)
        simpa using (show p ∈ D from mem_filter.mpr ⟨hp,div _ hn⟩)
      · intro n hn m hm e
        obtain ⟨p,hp,rfl,_⟩ := prop n (sub (mem_filter.mp hn).1)
        obtain ⟨q,hq,rfl,_⟩ := prop m (sub (mem_filter.mp hm).1)
        simpa using congrArg Nat.succ e
    refine card.trans (le_trans ?_ s.ternary)
    calc D.card = ∑ _p ∈ D, 1 := by simp
         _ ≤ ∑ p ∈ D, (p+1).factorization 3 := by
           exact sum_le_sum fun p hp => (by decide : Nat.Prime 3).factorization_pos_of_dvd
             (by omega) (mem_filter.mp hp).2
         _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  have len : X.card ≤ H.length+j := by
    have eq : F.card + G.card = X.card := card_filter_add_card_filter_not _
    omega
  rw [← sum_filter_add_sum_filter_not T (fun n => n ≠ 1 <<< n.log2),add_div]
  apply add_le_add
  · change ∑ n ∈ X, debit u n ≤ _
    calc ∑ n ∈ X, debit u n = ∑ _n ∈ X, 2/(u : ℚ) := by
           exact sum_congr rfl fun n hn => if_neg (mem_filter.mp hn).2
         _ = 2*(X.card : ℚ)/u := by rw [sum_const,nsmul_eq_mul]; ring
         _ ≤ _ := by gcongr; exact_mod_cast len
  · simp only [not_ne_iff]
    let Y := T.filter fun n => n = 1 <<< n.log2
    calc ∑ n ∈ Y, debit u n = ∑ n ∈ Y, if u < n then W n else 0 := by
           exact sum_congr rfl fun n hn => if_pos (mem_filter.mp hn).2
         _ ≤ _ := by
           rw [← sum_filter]
           apply dyad_sum (v := 1) hu _ (fun n hn => (mem_filter.mp hn).2.le)
           intro n hn
           refine ⟨n.log2,?_⟩
           simpa [Nat.shiftLeft_eq] using (mem_filter.mp (mem_filter.mp hn).1).2

private lemma short_bound (j : ℕ) {u n : ℕ} (hu : 0 < u) (hn : 0 < n) (le : n ≤ u) :
    (loss j n - debit u n) * (M : ℚ) ≤ fee j u n := by
  let k := mult j (n-1)
  have kp : 0 < k := lt_of_lt_of_le (by decide : 0 < 2) (mult_ge _ _)
  have raw : loss j n * (M : ℚ) ≤ (↑((k+2)*M/(k*n)+1) : ℚ) := by
    refine le_trans (le_of_eq ?_) (roundup (n := (k+2)*M) (mul_pos kp hn))
    simp only [loss,k,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
    ring
  rw [sub_mul]
  by_cases e : n = 1 <<< n.log2
  · simpa only [fee,forceNat_eq,k,debit,if_pos e,if_neg (not_lt.mpr le),beq_iff_eq.mpr e,cond_true,
      Nat.sub_zero,zero_mul,sub_zero] using raw
  · have a : (↑(2*M/u) : ℚ) ≤ 2/(u : ℚ) * M := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self (2*M) u
    simp only [fee,forceNat_eq,debit,if_neg e,beq_eq_false_iff_ne.mpr e,cond_false]
    refine le_trans (sub_le_sub raw a) (sub_le_iff_le_add.mpr ?_)
    exact_mod_cast (show (k+2)*M/(k*n)+1 ≤ (k+2)*M/(k*n)+1 - 2*M/u + 2*M/u by omega)

private lemma list_cost (j : ℕ) {u : ℕ} (hu : 0 < u) (l : List ℕ) (X : Finset ℕ) (sub : ∀ n ∈ X, n ∈ l)
    (pos : ∀ n ∈ X, 0 < n ∧ n ≤ u) :
    (∑ n ∈ X, (loss j n - debit u n)) * (M : ℚ) ≤ ((l.map fun n => fee j u n).sum : ℕ) := by
  induction l generalizing X with
  | nil =>
    have : X = ∅ := eq_empty_iff_forall_notMem.mpr (fun n hn => by simpa using sub n hn)
    simp [this]
  | cons n l ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add]
    by_cases h : n ∈ X
    · have key := ih (X.erase n) (fun m hm => (List.mem_cons.mp (sub m (mem_of_mem_erase hm))).resolve_left
        (mem_erase.mp hm).1) (fun _ hm => pos _ (mem_of_mem_erase hm))
      rw [← add_sum_erase X (fun n => loss j n - debit u n) h,add_mul]
      refine add_le_add ?_ key
      exact short_bound j hu (pos n h).1 (pos n h).2
    · refine le_trans (ih X ?_ pos) (le_add_of_nonneg_left (by positivity))
      intro m hm
      exact (List.mem_cons.mp (sub m hm)).resolve_left (fun e => h (e ▸ hm))

private lemma State.threshold (s : State j H lo a b P)
    (out : ∀ p ∈ P, p ∉ ({2,3,5,7,11,17,23,137,547,47,37,103,487,1951} : Finset ℕ))
    {u : ℕ} (hu : 0 < u) (l : List ℕ)
    (contains : ∀ p ∈ P, Supported j H (p+1) → p+1 ≤ u → p+1 ∈ l) :
    a*M/b ≤ tail j u H + (l.map fun n => fee j u n).sum := by
  obtain ⟨T,prop,hLoss⟩ := s.total_loss out
  have mp : 0 < M := by decide
  have bp : 0 < b := lt_trans s.pos.1 s.pos.2
  let V := fun n => loss j n - debit u n
  have ht := credit_sum s prop hu
  have decomp : (a : ℚ) / b ≤ 1 / (M : ℚ) + (∑ n ∈ T, debit u n) + ∑ n ∈ T.filter (fun n => ¬u < n), V n := by
    refine hLoss.trans ?_
    rw [add_assoc,add_le_add_iff_left]
    have eq : (∑ n ∈ T, loss j n) = (∑ n ∈ T, debit u n) + ∑ n ∈ T, V n := by
      simp [V,sum_sub_distrib]
    rw [eq,add_le_add_iff_left,← sum_filter_add_sum_filter_not T (fun n => u < n)]
    refine add_le_of_nonpos_left (sum_nonpos ?_)
    intro n hn
    obtain ⟨mem,big⟩ := mem_filter.mp hn
    apply sub_nonpos.mpr
    refine le_trans (le_W j n (by omega)) ?_
    unfold debit
    split
    · simp
    · exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast big.le)
  have hs : (∑ n ∈ T.filter (fun n => ¬ u < n), V n) * (M : ℚ) ≤
      ((l.map fun n => fee j u n).sum : ℕ) := by
    apply list_cost j hu
    · intro n hn
      obtain ⟨mem,le⟩ := mem_filter.mp hn
      obtain ⟨p,hp,rfl,supp⟩ := prop n mem
      exact contains _ hp supp (le_of_not_gt le)
    · intro n hn
      obtain ⟨p,_,rfl,_⟩ := prop n (mem_filter.mp hn).1
      exact ⟨by omega,le_of_not_gt (mem_filter.mp hn).2⟩
  have tf : ((2*((H.length : ℚ)+j) + 4) / u) * M + 1 ≤ (tail j u H : ℚ) := by
    have h := roundup (n := (2*(H.length+j)+4)*M) hu
    unfold tail
    push_cast at h ⊢
    rw [div_mul_eq_mul_div]
    linarith
  have fl : (↑(a*M/b) : ℚ) ≤ (a : ℚ)/b * M := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self (a*M) b
  have hl := mul_le_mul_of_nonneg_right decomp (by positivity : (0 : ℚ) ≤ M)
  have tt := mul_le_mul_of_nonneg_right ht (by positivity : (0 : ℚ) ≤ M)
  rw [add_mul,add_mul,div_mul_cancel₀ _ (by positivity : (M : ℚ) ≠ 0)] at hl
  apply Nat.cast_le (α := ℚ) |>.mp
  rw [Nat.cast_add]
  linarith

private def excluded (e : Entry) : Prop :=
  ∀ X, State e.2.2.2.1 e.2.2.2.2 e.1 e.2.1 e.2.2.1 X →
    (∀ p ∈ X, p ∉ ({2,3,5,7,11,17,23,137,547,47,37,103,487,1951} : Finset ℕ)) → False

private lemma sound {cuts : List Entry} (closed : ∀ e ∈ cuts, excluded e)
    (k : ℕ) (s : State j H lo a b P)
    (out : ∀ p ∈ P, p ∉ ({2,3,5,7,11,17,23,137,547,47,37,103,487,1951} : Finset ℕ))
    (pass : scan cuts k H j lo a b = true) : False := by
  induction k generalizing H j lo a b P with
  | zero => simp [scan] at pass
  | succ k ih =>
    let u := 62*b/a
    let l := roots j (max lo (b/a)) u H
    rw [scan,forceNat_eq,forceNat_eq,forceNat_eq,forceNat_eq,forceNat_eq,forceNat_eq] at pass
    change ((Nat.ble 1 u && Nat.ble (u+1) (2^68) && Nat.ble (tail j u H+1) (a*M/b)) &&
      (discard j u (a*M/b-tail j u H) (decreasing l)).all (fun n =>
      (cuts.contains (n, a*n-b, b*(n-1), left j n, nextH H n) ||
        scan cuts k (nextH H n) (left j n) n (a*n-b) (b*(n-1))))) = true at pass
    obtain ⟨check,branches⟩ := Bool.and_eq_true_iff.mp pass
    simp only [Bool.and_eq_true_iff,Nat.ble_eq] at check
    obtain ⟨⟨hu,_⟩,low⟩ := check
    have small : u < 64 * (max lo (b/a)+1) := by
      have pos := s.pos.1
      have high : b < (max lo (b/a)+1)*a := (Nat.div_lt_iff_lt_mul pos).mp (by omega)
      apply (Nat.div_lt_iff_lt_mul pos).mpr
      rw [mul_assoc]
      omega
    have inside : ∀ p ∈ P, Supported j H (p+1) → p+1 ≤ u → p+1 ∈ l := by
      intro p hp sup le
      exact root_mem s.cap s.good (s.simple p hp).1 (by have := s.high p (Or.inl hp); omega) (out p hp) (s.even hp) sup (s.lower hp) le small

    have some_small : ∃ p ∈ P, p+1 ≤ u := by
      by_contra! h
      have key := s.threshold out hu [] (fun p hp _ le => (not_le_of_gt (h p hp) le).elim)
      exact (not_le_of_gt low) (by simpa using key)
    obtain ⟨q,hq,lq⟩ := some_small
    have ne : P.Nonempty := ⟨q,hq⟩
    let p := P.min' ne
    have hp : p ∈ P := P.min'_mem ne
    have first : ∀ r ∈ P, p ≤ r := fun r hr => min'_le P _ hr
    have sup : Supported j H (p+1) := by
      apply s.root hp
      intro c hc d
      have hh := s.step hp hc d
      have := first c hc
      have := (s.simple c hc).1.two_le
      omega
    have mem := inside p hp sup (le_trans (Nat.add_le_add_right (first q hq) 1) lq)
    have retained : p+1 ∈ discard j u (a*M/b-tail j u H) (decreasing l) := by
      apply discard_mem (sorted_decreasing l) ((mem_decreasing _ _).mpr mem)
      have lb := s.threshold out hu ((decreasing l).filter (fun n => p+1 ≤ n)) (by
        intro r hr sp le
        exact List.mem_filter.mpr ⟨(mem_decreasing _ _).mpr (inside r hr sp le),
          decide_eq_true (Nat.add_le_add_right (first r hr) 1)⟩)
      exact Nat.sub_le_iff_le_add'.mpr lb
    have branch := List.all_eq_true.mp branches (p+1) retained
    have next := s.remove hp first
    have miss : ∀ q ∈ P.erase p, q ∉ ({2,3,5,7,11,17,23,137,547,47,37,103,487,1951} : Finset ℕ) :=
      fun q hq => out q (mem_of_mem_erase hq)
    rcases Bool.or_eq_true_iff.mp branch with prev|recu
    · exact closed _ (List.contains_iff_mem.mp prev) _ next miss
    · exact ih next miss recu

private lemma exclude (e : Entry) (cuts : List Entry)
    (pass : scan cuts 44 e.2.2.2.2 e.2.2.2.1 e.1 e.2.1 e.2.2.1 = true)
    (closed : ∀ x ∈ cuts, excluded x) : excluded e := by
  intro X s out
  exact sound closed 44 s out pass
private def e0 : Entry := (524288,18054913377121653469146321921233201029069576583147057802630171910164600168917985,12309876008186482352393865491218661924243249308725271748087939700587341243295813610465,0,[524287,154591,131071,97927,26407,16381,6007,5503,61])
private def e1 : Entry := (12242,3462783025743306359674860758226693087527498408569275,27354692933666577787699430028485992716712787959111002555,0,[12241,8191,6007,5503,4831,3301,61])
private def e2 : Entry := (4194272,222344234887824545245043820399604317831983930210030735663882002660054455,746549654887643464110693901255606309824327865895446905392891832229678510233015,0,[4194271,524287,24481,16381,15493,4831,1663,751,43])
private def e3 : Entry := (131072,829588489269521431021847787388126679473526565529177424427735,339494796476811734668653888702079132035297467128593039672041044695,0,[131071,24481,16381,15493,4831,1663,751,43])
private def e4 : Entry := (131072,196262388202403716733635415148737242997813524001643780765,11076886348514611056321688730042728047612700891866236671974045,0,[131071,20983,12241,9661,8191,1663,751,127])
private def e5 : Entry := (2288288,6717575201453601617325604586384941761951036871538859463670468521205321284397565,17044935934141361796110989596615961588624120604165681933314956412974818429460365388285,0,[2288287,1566847,1048573,131071,16381,9661,751,127,61])
private def e6 : Entry := (3405824,13636025499540909651315801966939987169415215150184436384219173661502375303538205,25369210609519319585574763533121223057095796247778961004091071091741173649931145012765,0,[3405823,1566847,1048573,131071,16381,9661,751,127,61,43])
private def e7 : Entry := (3405824,6245948673496298084348430548797546903402184450447953872527772492727940451249555,19083670429859750413193773779725481470263814134550752164584611083686479057577730747795,0,[3405823,1178641,1048573,131071,16381,12241,751,127,43])
private def e8 : Entry := (4194272,8989036779914530185863463323989858237116012288877419099410511802398202344490995,23501539997092710110095757396923731765204732592955158806580512643958529906958055753715,0,[4194271,1178641,1048573,16381,12241,1663,751,127,43])
private def e9 : Entry := (1178642,3479098312657565370848848339005630471145627661468435745772377264791415405,5603247858112341837257477496547965490356901734045119832881688532753017129069165,0,[1178641,1048573,131071,16381,12241,1663,751,127,43])
private def e10 : Entry := (6152192,5854750403542139482827404079448503906177715683163392571726713505915458509511135,30549038376172178171108076240731586186164575126248266325961151817850498159225465379295,0,[6152191,1566847,699007,524287,131071,16381,9661,1663,61])
private def e11 : Entry := (1566848,1758772269715287612679344289212122884643808615606260462176740424021919265,4965554284022095245597556421888004807744846531300518193593331516828801017267745,0,[1566847,699007,524287,131071,16381,9661,1663,751,61])
private def e12 : Entry := (1048574,128743230914888306958779755141923308449609943322855039267843727802399715,3323072483950188166401675804956304518100003996475328008293560512670175434537955,0,[1048573,699007,131071,16381,12241,9661,1663,751,61])
private def e13 : Entry := (699008,3145110576259660538094838896163418531885062095114563769181739188575,3169137946476008982113477845563737115203237157999803550438129260118442335,0,[699007,524287,131071,16381,12241,9661,1663,751,61])
private def e14 : Entry := (1048574,6985232660200646876347524537175653024381127522539229300893042480285,4753990280426645464783150676540155560816993243952246555890800110256657565,0,[1048573,131071,16381,12241,9661,1663,751,127,61,43])
private def e15 : Entry := (11184128,26486452488483661306728483424515212415182249919992846848187179412113820019011295,155887189905951690380883283607013722763822498116743774634353570416799629703449880243935,0,[11184127,6152191,524287,499711,131071,16381,12241,9661,1663])
private def e16 : Entry := (49217528,1674214395809771342261618599406613514658187548394975755951497365161418513742002751305,2877296478471538904053417115269436372811399933709995217938344334574995272035600696350392813385,0,[49217527,4194271,524287,499711,16381,12241,9661,1663,127,43])
private def e17 : Entry := (6152192,1221821300488100423492251877994396169457092974299182104536153234124627093512895,58460809671959724917780145988835163798689030712778299851155551447657970950787525272255,0,[6152191,4194271,524287,499711,16381,12241,9661,1663,127,43])
private def e18 : Entry := (6152192,3614470911560347006180990215895837660421782214925981986417320496729717025,13938252838683939334816502316811470646195496359862846213598394440334916592367905,0,[6152191,524287,499711,131071,16381,12241,9661,1663,127,43])
private def e19 : Entry := (4194272,1743160595685725448056108228522478461928538876459986068735097742208892225,9502437371004854192234952716655767644191968473146932507647365214710981981994305,0,[4194271,524287,499711,16381,12241,9661,1663,751,127,43])
private def e20 : Entry := (33548288,659731695316810077731154439971114703721881825607891650040675236186640741523194368531230830325,27445838223536243071877425208673563082327617195665901477256885013364318655595706514139995327987658485,0,[33548287,7995391,6267367,6152191,131071,9661,1663,127,43])
private def e21 : Entry := (49217528,1349975332613267563616770709867835390720441221155401050966698866424031124827570426507263405725,40264836288199367045735900491681489585166083805511464383747242417508641030416408040260329889126870685,0,[49217527,7995391,6267367,131071,16381,9661,1663,127,43])
private def e22 : Entry := (7995392,44050868918751482898061186751668918658375224040700723259457614424017398629695891949835,818099541819713270960076894795658660077863802574059935675907536303249064716648767018715302155,0,[7995391,6267367,6152191,131071,16381,9661,1663,127,43])
private def e23 : Entry := (6267368,18307077571499964708467723938333817600445478040820253959318018560845277322688245,102321392639798762932303985483093779913685747523049208684841996633216444913907120617205,0,[6267367,6152191,131071,16381,9661,1663,127,61,43])
private def e24 : Entry := (6152192,6851261776240595276276177223812209603486709262509638611814528924732534477679325,68475908595861930090074120359660002577215381506978469197636092805925897051424965651165,0,[6152191,4194271,783421,16381,9661,1663,127,61,43])
private def e25 : Entry := (6267368,2710239955986412541638437783109941984781860236384633911457725287209435796160245,56644625052222426476419271890288664117705210011554261737100591236411732351290441285365,0,[6267367,3405823,131071,16381,9661,751,127,61,43])
private def e26 : Entry := (3405824,1874513483349001428353666829540248804567648243125939998856397360307778755,9038025865123651842379626387012068085003672197839102407294896124068006924006595,0,[3405823,783421,131071,16381,9661,751,127,61,43])
private def e27 : Entry := (4194272,2922794113728045258229054784484395119102327994047563330269652712086549795,11130328787884174937038547788854410173093680203845828128163786333344640478721315,0,[4194271,783421,16381,9661,1663,751,127,61,43])
private def e28 : Entry := (783422,1329549482501120974211854117131562657949135200953802066101068620605,2653698053340896412520447007085238453379307203527341969120208573395624765,0,[783421,131071,16381,9661,1663,751,127,61,43])
private def e29 : Entry := (391712,6020854703397226321984773804884876622070324022822858236861185,3387320550943740865410101346638957155066442185654127179537194654465,0,[391711,131071,16381,9661,1663,751,127,61,43])
private def e30 : Entry := (499712,10065107162626220211315531378382931920640777634541881297361185,4321250462286348077013275486341460716996476716342940451030762674465,0,[499711,131071,16381,12241,9661,1663,751,127,43])
private def e31 : Entry := (131072,37446782029898091567877384939796808320096792701102065375,8647499179098214922251612404652810758611430839711233995310815,0,[131071,16381,12241,9661,1663,751,127,61,43])
private def e32 : Entry := (16382,789050814288628643918694278527597977736555938707745,65975686300541042047833711535372513817789067297199487265,0,[16381,12241,9661,1663,751,127,61,43])
private def e33 : Entry := (15494,527961652334545234566441837788073140361801511077705,62399200772497549871624912570510124936145901937336649545,0,[15493,12241,9661,8191,1663,751,43])
private def e34 : Entry := (9662,50893856560458017868367282011005451590694885,329023265488258350519042761041425993581896660965,0,[9661,8191,6121,1663,751,127,61,43])
private def e35 : Entry := (3405824,73295562441567463711956322494090590101583461206261077923543136276918716515,359680127184767275734907065526767988120892695479129565192182690484408857305696355,0,[3405823,783421,524287,262111,6007,4831,127,61,43])
private def e36 : Entry := (524288,239119424926169544305569757369851653382923655914213375442951905,134802876730022729415899239329796019170141078244066707671804279529185,0,[524287,391711,262111,6007,4831,1663,127,61,43])
private def e37 : Entry := (391712,946495052275303709777890190680248358451955315435444625695,257116573041144887086460734921514397973135092504805016473428255,0,[391711,262111,6007,4831,1663,127,61,43])
private def e38 : Entry := (2473454,285840043344054765203439590916859879107588398591016410397678623333205,620883125444194751327539423096496583818668544015581447319203242601449593685,0,[2473453,524287,12241,8191,6007,1663,127,61,43])
private def e39 : Entry := (2096894,108240246760995865726847298605610363021828980513855442706503252436605,446226238018174028103282703735256915521200949624707980305547903086028777085,0,[2096893,524287,154591,12241,6007,1663,127,61,43])
private def e40 : Entry := (1236728,217048229568159764017823536612932081537130235522165788264982025,251018768274228275745502107012543429698752530982226647249494226331145,0,[1236727,524287,12241,8191,6007,1663,127,61,43])
private def e41 : Entry := (1048448,153104438958231519505991116021091716828077824888845192185175425,212803532663886058136148436632320731444666442028614707715437985193345,0,[1048447,524287,154591,12241,6007,1663,127,61,43])
private def e42 : Entry := (499712,305554018445283806511269207957115510850700142349043581695,193455985895435489425813982805610563210572409114910221280166655,0,[499711,154591,12241,8191,6007,1663,127,43])
private def e43 : Entry := (391712,155846800074093674136386514080641883497927026203396881695,151645326380821977099713676542578649110739065073233524352826655,0,[391711,154591,8191,6007,1663,127,61,43])
private def e44 : Entry := (524288,339620727692416849967242514297006398497197847000852964095,202970233749427542008464363608576047663512263403505096314299135,0,[524287,154591,12241,8191,6007,1663,127,61,43])
private def e45 : Entry := (2096894,396787076494979004870011544919913501709236226102381273653918396301405,1130667764746423975140853599898834854009665458801015983734148361301912174685,0,[2096893,1566847,131071,6007,4831,1663,127,61,43])
private def e46 : Entry := (2096894,713794089800306864029747315679069247286607523727600471489480995,721619765520452204421269977157204790263290199235162069898431921752355,0,[2096893,131071,12241,6007,4831,1663,127,61,43])
private def e47 : Entry := (16777184,8655355033173976173249322526233673629982505183521592802463926411564890085665,96821096019095904009269686945238507788809090330698903183876383804572453737008879905,0,[16777183,7995391,4194271,12241,8191,6007,4831,1663,127,43])
private def e48 : Entry := (9430112,1143699480485118577606454457774802788279639890573326975921524803111775,6806565853166271530920217745089089039688451102212540901997194812866617936735,0,[9430111,4194271,524287,12241,8191,6007,1663,127,43])
private def e49 : Entry := (7995392,859879311059613205059582259608421784172283835215345621738016067602175,5770998386266389536865020006352586592684188420111940317029168949553238689535,0,[7995391,4194271,524287,12241,8191,6007,4831,1663,127,43])
private def e50 : Entry := (16777184,2688900471469676439701798339678353468817833783227680138169401444588144509185,78620460076863242523089927427410639492013067934182586327497535833626479572717355265,0,[16777183,7995391,3405823,131071,12241,8191,6007,4831,127,43])
private def e51 : Entry := (7995392,439588329237760694190499914191750410941858115398975306223894243138335,4686153812404814474699949772700854457629333120714161985805217469084439239455,0,[7995391,3405823,524287,131071,12241,8191,6007,4831,127,43])
private def e52 : Entry := (2288288,29725101844059418507713248527535801858106557237212080744425025,393790515214878457709951507757681213405037642783394382973832840865345,0,[2288287,524287,131071,12241,8191,6007,4831,127,61])
private def e53 : Entry := (3405824,128285795946542647009908607762603507754425335684525652854482145,586106897386858813371347289044507574129812178130395622403609463137505,0,[3405823,524287,131071,12241,8191,6007,4831,127,61,43])
private def e54 : Entry := (3109214,102126381415165089234556256247561994777745288799899404909392195,535063385485648388568274633946608654672563932946997470015439378297155,0,[3109213,524287,131071,8191,6007,4831,1663,61,43])
private def e55 : Entry := (4194272,197822689741207603258386443463798514070589421878820504477186305,721790639915720136371694643370485144839594263759200809194843497904385,0,[4194271,524287,12241,8191,6007,4831,1663,127,61,43])
private def e56 : Entry := (1048448,504523218328567249339496599487445578056664533821064475295,344137619573555829706747066806558460666943997254586700369752735,0,[1048447,131071,12241,6007,4831,1663,127,61,43])
private def e57 : Entry := (524288,88194647959871743283612661457946505433667263020890219295,172089652746739573187258201334745691167689036726334757385691935,0,[524287,131071,12241,8191,6007,4831,1663,127,61,43])
private def e58 : Entry := (499712,68674480557969536406267187440446182614713544829526737695,164022934888192876910886562221048975235123236379222578373985055,0,[499711,131071,12241,8191,6007,4831,1663,127,43])
private def e59 : Entry := (131072,794277644934171829319070394592298291786853767552225,328235589947375336766424117582060381370678725061530721505,0,[131071,12241,8191,6007,4831,1663,127,61,43])
private def e60 : Entry := (154592,1386177947881390114582247165522903956970121445793025,387135736246421410426854687620665871294753185571080527105,0,[154591,12241,8191,6007,1663,127,61,43])
private def e61 : Entry := (262112,4092007904211530847213912404062815569236487974893825,656393547899203461445965864940005253804807862186165352705,0,[262111,12241,6007,4831,1663,127,61,43])
private def e62 : Entry := (2795522,61661449244246917680556849515874768047070396746894162293529112433611066155,284605468555445810861353223670304627322465443686883677127949685669812591989705515,0,[2795521,524287,391711,131071,9661,1663,751,61])
private def e63 : Entry := (6152192,81559833763919455630798006063960817480653206417443504014121897368699274625,469868189210406438180483606501416322406535822517934993166990142753546349967836545,0,[6152191,1048573,391711,131071,9661,5503,1663,127,61])
private def e64 : Entry := (1397762,58475345695189122227120044048520245359308115787325659082348765057835,101807666104259567666046230262732645300273345715122038835676671958397948715,0,[1397761,524287,391711,131071,9661,1663,751,61])
private def e65 : Entry := (524288,93944171588795225432610960672890846287590279616200539467020075,72836247473108469664017117563541009729326648629574039364152149014315,0,[524287,391711,131071,9661,5503,1663,751,127,61])
private def e66 : Entry := (391712,444161517339804977644513345106903624637911153403822999765,138924382014256446686675652006517441266570883179583013433772245,0,[391711,131071,9661,5503,1663,751,127,61])
private def e67 : Entry := (499712,664406921216597738495213772954001423943683543131604539765,177227705784943755039417776727814222967339192937018892055632245,0,[499711,131071,12241,9661,5503,1663,751,127])
private def e68 : Entry := (6152192,174063968007389143235303514352265006850892248029816219622449690824160046405,1495411639106964105410277113217079329723739709500821423257252285558765065865784645,0,[6152191,2795521,154591,131071,16381,6121,1663,61])
private def e69 : Entry := (2795522,67802457402946541615201741675765003299593770322870322753672588210875,243069768007359346517407719171443040328842149000383997060112776986079441595,0,[2795521,154591,131071,16381,6121,1663,751,61])
private def e70 : Entry := (31975712,25059364412214897519992276706435823856478957321380653551157645204342054011187364601249645,795734001924437786605217939859390667243685432924766365673829884190751327690432059934932190871405,0,[31975711,12535807,6152191,4194271,1236727,5503,1663,127])
private def e71 : Entry := (33554168,27524857335009835869906168861379582918775776765633828651198399217358907982339445281526645,835014789449119892060002851083997818435876240932528726876558130755157560211764537189203513447285,0,[33554167,12535807,6152191,1236727,16381,5503,1663,127,61])
private def e72 : Entry := (12535808,1561964934591105707041496345126984256955416840414414529160618992874590087498213875,24885576490369136329922982474397228172461448407660626081897909453545890744710322780154355,0,[12535807,6152191,4194271,1236727,16381,5503,1663,127,61])
private def e73 : Entry := (6152192,282959378868331531972994238493560464105603848713659657493008946228180680205,1985159510701555658117820613734498957463324731121069914517502499324207108861066765,0,[6152191,4194271,1236727,16381,6121,5503,1663,127,61])
private def e74 : Entry := (6152192,140795668151410676841575775980372771191462691833908263107450699758461474925,1611984995775452848945099197484156947132079216083308803716246259422881599239182445,0,[6152191,3405823,1236727,131071,16381,6121,5503,127,61])
private def e75 : Entry := (7995392,21507595063480207790714426651079202108386622082478196009250731308643389975,1521431768785273176958774589581293282558407210859531118631069202216023081561231895,0,[7995391,2473453,131071,16381,6121,5503,1663,751,127])
private def e76 : Entry := (4194272,98442081600829640684265007740449326539792946670310356219835537269235,322675208019639776807615468007169959037897999447850353559813487475308732915,0,[4194271,1236727,16381,6121,5503,1663,751,127,61])
private def e77 : Entry := (2473454,26489782637544067677229835996391540550976448630104473874986090884585,190288601118478530563267586235781750080566067483070073575022059861240442345,0,[2473453,131071,16381,6121,5503,1663,751,127,61])
private def e78 : Entry := (1236728,41812846543495926360042242552122180258932959813417736416546925,76932369896852105361722089013125274699202316552232879935467566944365,0,[1236727,131071,16381,6121,5503,1663,751,127,61])
private def e79 : Entry := (1397762,55357166687496034726884030638269633495965108346825045900917435,86949719929615748376566557422191799070313601293062723213351921515195,0,[1397761,154591,131071,16381,6121,1663,751,61])
private def e80 : Entry := (499712,1170203375464953721027709016359428065691314296199757793115,201080507092247071718547841353262396360986865491194727316162395,0,[499711,131071,16381,6121,5503,4831,1663,751,127])
private def e81 : Entry := (131072,3147006622112154982722629192717898800013240483748005,402393597683955469698581462792018579460902132414925281445,0,[131071,16381,6121,5503,4831,1663,751,127,61])
private def e82 : Entry := (1048574,30269077267091850180761313702985879007045767234836348582478297598265,163925202048585165240941171237242215440754663910377584139207973640294009145,0,[1048573,783487,131071,15493,8191,5503,4831,1663,751])
private def e83 : Entry := (1048448,305616276404568866768472462846652482406099035303593275909656045,209200030446068202301284348158918115540902668973893701288562374659565,0,[1048447,524287,131071,15493,6121,5503,4831,1663,751])
private def e84 : Entry := (15494,34702235662617805010990717730960432225199515795,2903618534262431963060468566501595641326930990655635,0,[15493,8191,6121,5503,4831,1663,751])
private def e85 : Entry := (9662,21013897352038774429578476981352088526838885,221049326087399060298656124284088297238576159845,0,[9661,6121,5503,1663,751,127,61])
private def e86 : Entry := (131072,1864239355721675075753075118396035054453217920548155,394899255234033737376144232476989970073785183698163072315,0,[131071,16381,6007,5503,4831,3061,1663,127,61])
private def e87 : Entry := (6008,4388797202431647794629990787230476979095,22454447086184168304950116388377945052728215,0,[6007,5503,4831,3061,1663,127,61])
private def e88 : Entry := (6122,4543001632440173764587791398550917765065,22880584420598184483868763511446878919219145,0,[6121,5503,4831,1663,751,127,61])
private def e89 : Entry := (6008,1538735151174330588402591573019739625,4080401069631867763937873230670169916905,0,[6007,4831,3061,1663,127,61,43])
private def e90 : Entry := (4832,369176016871131250349742898980255,679274358187425963698663764053632415,0,[4831,3061,1663,751,127,61,43])
private def e91 : Entry := (1664,49456778302173210082439325,45935119836316972250682257565,0,[1663,1531,751,151,127,61,43])
private def e92 : Entry := (524288,46137528459141235103303470315032920076833805,14912660602103791635928446777004149538236291863565,0,[524287,8191,6121,6007,1117,151,127,61])
private def e93 : Entry := (8192,142252398533263093020558251302668479475,28443697063066205410258974143940531690154995,0,[8191,6121,6007,1117,151,127,61])
private def e94 : Entry := (4832,114013137670078353724329392645565,456253432408511606404935312355927485,0,[4831,3061,1117,751,127,61])
private def e95 : Entry := (6122,169664675442974922136017380604315,578084715332746748665826753659828635,0,[6121,1117,751,151,127,61])
private def e96 : Entry := (1532,46321285007123009786595,27621839949679478202454755,0,[1531,751,151,127,61,43,13])
private def e97 : Entry := (1236728,9434433112324605349635624904563032278655552427558519102170902179475632135,9714525289724568461935395232190911211353032049167017604871599525769371798745095,0,[1236727,1048447,524287,499711,131071,26407,8221,751])
private def e98 : Entry := (524288,3681687707588339047468225799265960892878776979289682515812015,3944167277094001818140275161701616334986286209165970140601596731055,0,[524287,263071,154591,131071,26407,8191,751,61])
private def e99 : Entry := (263072,21371086349414287884568385510323684175872588658219983185,7522916412373379118956363903170622836321110783151156028285265,0,[263071,154591,131071,26407,8191,751,61])
private def e100 : Entry := (499712,66318232132399278937080669398736966137529355390467091185,14289998074069409600118612703100285125159590340855690403162865,0,[499711,154591,131071,26407,8221,8191,751])
private def e101 : Entry := (154592,189938918961227987882489367344545647234857871586575,28596524939553881343653857335740628333495941335803475215,0,[154591,131071,26407,8221,8191,751,61])
private def e102 : Entry := (26408,29270457393328717607919689479231110001455,1411310073265022603248260255804028433055232815,0,[26407,8221,8191,4831,751,61])
private def e103 : Entry := (6008,647679859600069797781436344713525,4767595856912145323493666960566010165,0,[6007,4831,4111,3301,61])
private def e104 : Entry := (131072,14201965311413490628557859677315352395,1008803710074939258461758550996256533333835,0,[131071,9661,8191,1663,751,257,127,61])
private def e105 : Entry := (4832,24048721481656351778553255,97261519425035863326522228135,0,[4831,1663,751,257,127,61])
private def e106 : Entry := (3302,30061330966613924652675,39962926796067064972977795,0,[3301,751,257,151,61])
private def e107 : Entry := (388112,5845253812761237410016897200958709581045,774821323132496938420315136943833160914191605,0,[388111,262111,9661,1663,61,43,47])
private def e108 : Entry := (1178642,179906678711874185535568906571930528889240451832685947560463265,522251861466957834216450202042064400362501915389701265425608232995745,0,[1178641,1048573,1048447,770047,131071,1663,191,127,43])
private def e109 : Entry := (1270532,228477639644448845286791326910492025513617353109338480777217715,562968011295615377426087071169852503567218449945312048759939162031795,0,[1270531,1048573,1048447,770047,131071,9661,127,61,43])
private def e110 : Entry := (1048574,528577222032589615314206337344232197457578640512052815505,443096635419061303837597879288149996786554952177721007011980945,0,[1048573,1048447,770047,131071,9661,1663,191,127,61,43])
private def e111 : Entry := (1048448,772779699706573010866545946937609845457344410570405,383587170415956758317700100941660050195491008165600448165,0,[1048447,699007,524287,131071,9661,1663,191,61,47])
private def e112 : Entry := (699008,1086026147283316915480360095547630829020890075,365862242360326042535006634519112601967949746783195,0,[699007,524287,131071,9661,8191,1663,191,61,47])
private def e113 : Entry := (770048,1249591992858564031287800407669426938382294875,403044779441181544785609091027041362686802562293595,0,[770047,524287,131071,9661,8191,1663,191,127,61,43])
private def e114 : Entry := (1048448,1890593279572370295938580009227817096690502875,548760127460750404956888988152708127666090623077595,0,[1048447,524287,131071,9661,1663,191,127,61,43,47])
private def e115 : Entry := (2096894,8132283708875118587797218821710218570802508609657464489401165,602943195786121099593206846545138077839839115069216077946944910941005,0,[2096893,1048573,499711,131071,9661,1663,191,127,43,47])
private def e116 : Entry := (770048,221391334494157204417280226290263311546090774282405,201405909779332270926361504486213866389584795206294651045,0,[770047,524287,499711,131071,9661,8191,1663,191,127,43])
private def e117 : Entry := (1048448,395992021460917900367170705418542809355313949594405,274221472053539045611411953158777931184149811348728075045,0,[1048447,524287,499711,131071,9661,1663,191,127,43,47])
private def e118 : Entry := (524288,627157639966812844647595111811348770866462555,261550151847007092977911094369842186762086983270235,0,[524287,499711,131071,9661,8191,1663,191,127,43,47])
private def e119 : Entry := (2096894,174949346612030835684862367737509621312400327757901905025,446595939472168078611869179067519511454137145405957968248749185,0,[2096893,524287,388111,131071,9661,1663,61,43,47])
private def e120 : Entry := (776222,84222510908538342456649944681997499870690156538975,157680288850352538840717352016082828412525126800604195935,0,[776221,524287,131071,9661,8191,1663,61,43,47])
private def e121 : Entry := (1048448,185001811460641375340425176388718421364653828744405,212979841828919300418223142080935704136614097813268473045,0,[1048447,524287,388111,131071,9661,1663,61,43,47])
private def e122 : Entry := (1048574,185048457232424985216569834427241732275838797934335,213005437266810241812354362939884413893732210008090406655,0,[1048573,388111,131071,9661,8191,1663,61,43,47])
private def e123 : Entry := (499712,334689177709587653220335421008307618961630635,193616265487211717747626877544119577533717870486955,0,[499711,388111,131071,9661,8191,1663,43,47])
private def e124 : Entry := (524288,370204537965157747179825702565959612579120555,203138395959852334374768721815156802524699958904235,0,[524287,388111,131071,9661,8191,1663,61,43,47])
private def e125 : Entry := (4194272,101516056902248401048489686047996574707135614489200818715,1959746402773224179101289459497946073643756456650696152886409755,0,[4194271,3405823,524287,262111,9661,191,127,61,43,47])
private def e126 : Entry := (3405824,135603910723097684026458914472853205998601566838085,467243628934139968328534198075886387323030976455907630405,0,[3405823,524287,262111,131071,9661,191,127,61,43,47])
private def e127 : Entry := (2288288,46093527117481900555748457116098791616449434605605,313929268174774891621378014803610121133205273445319825445,0,[2288287,524287,262111,131071,9661,191,127,61,47])
private def e128 : Entry := (4194272,198755597051842845923627970934585360050711820426725,575410525671247207826504624432316674602219920603829427685,0,[4194271,524287,262111,9661,1663,191,127,61,43,47])
private def e129 : Entry := (3405824,135474651729781952194018568183193664510359567755535,467184809853160174364713460088728573946839462944326969615,0,[3405823,524221,131071,9661,191,127,61,43,47])
private def e130 : Entry := (524222,80053173884153082282901831964693236476153585,137172369161039835119063280766125712917799739723505,0,[524221,131071,9661,1663,191,127,61,43,47])
private def e131 : Entry := (524288,80096196995547153264602175998584756448250555,137189639313064703693801526995350723547004931394235,0,[524287,262111,131071,9661,1663,191,127,61,43,47])
private def e132 : Entry := (770048,240298619059287826941519596743735488911149755,201497405398393505628216576909572121023791370767035,0,[770047,262111,131071,9661,1663,191,127,61,43])
private def e133 : Entry := (524288,2302447150552465031073202591804562350245,523402830530060560960057101744492690299166885,0,[524287,131071,9661,8191,1663,191,127,61,43,47])
private def e134 : Entry := (262112,651865324152590631823394452901817759045,261668970073766283912821654924403472805934405,0,[262111,131071,9661,1663,191,127,61,43,47])
private def e135 : Entry := (388112,1445123708315840411763113670151855209045,387456480820337590622633637330616251260664405,0,[388111,131071,9661,8191,1663,61,43,47])
private def e136 : Entry := (312644,969999710410823472140171369457999444945,312115751764605500346632917582742711860493265,0,[312643,131071,9661,8191,191,127,61,43])
private def e137 : Entry := (262112,20204592626084059983634853517183675,1996391040533499278351593067302480890555,0,[262111,9661,1663,191,127,61,43,47])
private def e138 : Entry := (131072,6295701461613093491585073152778075,998313577353740529442952241319149035355,0,[131071,9661,8191,1663,191,127,61,43,47])
private def e139 : Entry := (16382,728293316744126884615592692965,12914532603635992175241642039397605,0,[16381,4831,1663,191,127,61,43,47])
private def e140 : Entry := (4832,23050796984307389992695,96250137094415486979051255,0,[4831,1663,191,127,61,43,47])
private def e141 : Entry := (258,38418331350356265,16120251981934645545,0,[257,151,127,61,13,47])
private def e142 : Entry := (192,12544528569726615,11980420733655709335,0,[191,151,127,61,43,13,47])
private def e143 : Entry := (4,31783,162855,1,[5,7,11,47])

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b0 : excluded e0 := by
  apply exclude e0 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b1 : excluded e1 := by
  apply exclude e1 [e0]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b0, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b2 : excluded e2 := by
  apply exclude e2 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b3 : excluded e3 := by
  apply exclude e3 [e2]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b2, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b4 : excluded e4 := by
  apply exclude e4 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b5 : excluded e5 := by
  apply exclude e5 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b6 : excluded e6 := by
  apply exclude e6 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b7 : excluded e7 := by
  apply exclude e7 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b8 : excluded e8 := by
  apply exclude e8 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b9 : excluded e9 := by
  apply exclude e9 [e7,e8]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b7, b8, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b10 : excluded e10 := by
  apply exclude e10 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b11 : excluded e11 := by
  apply exclude e11 [e10]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b10, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b12 : excluded e12 := by
  apply exclude e12 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b13 : excluded e13 := by
  apply exclude e13 [e11,e12]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b11, b12, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b14 : excluded e14 := by
  apply exclude e14 [e5,e6,e9]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b5, b6, b9, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b15 : excluded e15 := by
  apply exclude e15 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b16 : excluded e16 := by
  apply exclude e16 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b17 : excluded e17 := by
  apply exclude e17 [e16]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b16, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b18 : excluded e18 := by
  apply exclude e18 [e15]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b15, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b19 : excluded e19 := by
  apply exclude e19 [e17]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b17, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b20 : excluded e20 := by
  apply exclude e20 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b21 : excluded e21 := by
  apply exclude e21 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b22 : excluded e22 := by
  apply exclude e22 [e20,e21]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b20, b21, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b23 : excluded e23 := by
  apply exclude e23 [e22]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b22, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b24 : excluded e24 := by
  apply exclude e24 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b25 : excluded e25 := by
  apply exclude e25 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b26 : excluded e26 := by
  apply exclude e26 [e25]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b25, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b27 : excluded e27 := by
  apply exclude e27 [e24]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b24, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b28 : excluded e28 := by
  apply exclude e28 [e23,e26,e27]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b23, b26, b27, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b29 : excluded e29 := by
  apply exclude e29 [e28]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b28, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b30 : excluded e30 := by
  apply exclude e30 [e18,e19]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b18, b19, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b31 : excluded e31 := by
  apply exclude e31 [e13,e14,e29,e30]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b13, b14, b29, b30, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b32 : excluded e32 := by
  apply exclude e32 [e31]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b31, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b33 : excluded e33 := by
  apply exclude e33 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b34 : excluded e34 := by
  apply exclude e34 [e4,e32,e33]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b4, b32, b33, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b35 : excluded e35 := by
  apply exclude e35 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b36 : excluded e36 := by
  apply exclude e36 [e35]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b35, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b37 : excluded e37 := by
  apply exclude e37 [e36]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b36, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b38 : excluded e38 := by
  apply exclude e38 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b39 : excluded e39 := by
  apply exclude e39 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b40 : excluded e40 := by
  apply exclude e40 [e38]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b38, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b41 : excluded e41 := by
  apply exclude e41 [e39]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b39, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b42 : excluded e42 := by
  apply exclude e42 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b43 : excluded e43 := by
  apply exclude e43 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b44 : excluded e44 := by
  apply exclude e44 [e40,e41]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b40, b41, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b45 : excluded e45 := by
  apply exclude e45 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b46 : excluded e46 := by
  apply exclude e46 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b47 : excluded e47 := by
  apply exclude e47 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b48 : excluded e48 := by
  apply exclude e48 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b49 : excluded e49 := by
  apply exclude e49 [e47]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b47, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b50 : excluded e50 := by
  apply exclude e50 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b51 : excluded e51 := by
  apply exclude e51 [e50]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b50, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b52 : excluded e52 := by
  apply exclude e52 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b53 : excluded e53 := by
  apply exclude e53 [e51]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b51, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b54 : excluded e54 := by
  apply exclude e54 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b55 : excluded e55 := by
  apply exclude e55 [e48,e49]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b48, b49, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b56 : excluded e56 := by
  apply exclude e56 [e45,e46]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b45, b46, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b57 : excluded e57 := by
  apply exclude e57 [e52,e53,e54,e55]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b52, b53, b54, b55, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b58 : excluded e58 := by
  apply exclude e58 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b59 : excluded e59 := by
  apply exclude e59 [e56,e57,e58]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b56, b57, b58, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b60 : excluded e60 := by
  apply exclude e60 [e42,e43,e44]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b42, b43, b44, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b61 : excluded e61 := by
  apply exclude e61 [e37]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b37, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b62 : excluded e62 := by
  apply exclude e62 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b63 : excluded e63 := by
  apply exclude e63 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b64 : excluded e64 := by
  apply exclude e64 [e62]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b62, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b65 : excluded e65 := by
  apply exclude e65 [e63,e64]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b63, b64, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b66 : excluded e66 := by
  apply exclude e66 [e65]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b65, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b67 : excluded e67 := by
  apply exclude e67 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b68 : excluded e68 := by
  apply exclude e68 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b69 : excluded e69 := by
  apply exclude e69 [e68]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b68, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b70 : excluded e70 := by
  apply exclude e70 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b71 : excluded e71 := by
  apply exclude e71 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b72 : excluded e72 := by
  apply exclude e72 [e70,e71]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b70, b71, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b73 : excluded e73 := by
  apply exclude e73 [e72]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b72, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b74 : excluded e74 := by
  apply exclude e74 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b75 : excluded e75 := by
  apply exclude e75 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b76 : excluded e76 := by
  apply exclude e76 [e73]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b73, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b77 : excluded e77 := by
  apply exclude e77 [e75]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b75, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b78 : excluded e78 := by
  apply exclude e78 [e74,e76,e77]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b74, b76, b77, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b79 : excluded e79 := by
  apply exclude e79 [e69]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b69, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b80 : excluded e80 := by
  apply exclude e80 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b81 : excluded e81 := by
  apply exclude e81 [e78,e79,e80]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b78, b79, b80, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b82 : excluded e82 := by
  apply exclude e82 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b83 : excluded e83 := by
  apply exclude e83 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b84 : excluded e84 := by
  apply exclude e84 [e82,e83]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b82, b83, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b85 : excluded e85 := by
  apply exclude e85 [e66,e67]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b66, b67, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b86 : excluded e86 := by
  apply exclude e86 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b87 : excluded e87 := by
  apply exclude e87 [e86]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b86, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b88 : excluded e88 := by
  apply exclude e88 [e81,e84,e85]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b81, b84, b85, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b89 : excluded e89 := by
  apply exclude e89 [e59,e60,e61]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b59, b60, b61, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b90 : excluded e90 := by
  apply exclude e90 [e87,e88,e3,e34,e89]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b87, b88, b3, b34, b89, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b91 : excluded e91 := by
  apply exclude e91 [e90]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b90, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b92 : excluded e92 := by
  apply exclude e92 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b93 : excluded e93 := by
  apply exclude e93 [e92]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b92, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b94 : excluded e94 := by
  apply exclude e94 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b95 : excluded e95 := by
  apply exclude e95 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b96 : excluded e96 := by
  apply exclude e96 [e1,e91]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b1, b91, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b97 : excluded e97 := by
  apply exclude e97 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b98 : excluded e98 := by
  apply exclude e98 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b99 : excluded e99 := by
  apply exclude e99 [e98]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b98, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b100 : excluded e100 := by
  apply exclude e100 [e97]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b97, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b101 : excluded e101 := by
  apply exclude e101 [e99,e100]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b99, b100, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b102 : excluded e102 := by
  apply exclude e102 [e101]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b101, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b103 : excluded e103 := by
  apply exclude e103 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b104 : excluded e104 := by
  apply exclude e104 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b105 : excluded e105 := by
  apply exclude e105 [e104]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b104, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b106 : excluded e106 := by
  apply exclude e106 [e102,e103]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b102, b103, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b107 : excluded e107 := by
  apply exclude e107 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b108 : excluded e108 := by
  apply exclude e108 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b109 : excluded e109 := by
  apply exclude e109 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b110 : excluded e110 := by
  apply exclude e110 [e108,e109]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b108, b109, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b111 : excluded e111 := by
  apply exclude e111 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b112 : excluded e112 := by
  apply exclude e112 [e111]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b111, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b113 : excluded e113 := by
  apply exclude e113 [e110]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b110, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b114 : excluded e114 := by
  apply exclude e114 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b115 : excluded e115 := by
  apply exclude e115 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b116 : excluded e116 := by
  apply exclude e116 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b117 : excluded e117 := by
  apply exclude e117 [e115]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b115, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b118 : excluded e118 := by
  apply exclude e118 [e116,e117]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b116, b117, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b119 : excluded e119 := by
  apply exclude e119 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b120 : excluded e120 := by
  apply exclude e120 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b121 : excluded e121 := by
  apply exclude e121 [e119]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b119, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b122 : excluded e122 := by
  apply exclude e122 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b123 : excluded e123 := by
  apply exclude e123 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b124 : excluded e124 := by
  apply exclude e124 [e120,e121,e122]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b120, b121, b122, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b125 : excluded e125 := by
  apply exclude e125 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b126 : excluded e126 := by
  apply exclude e126 [e125]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b125, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b127 : excluded e127 := by
  apply exclude e127 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b128 : excluded e128 := by
  apply exclude e128 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b129 : excluded e129 := by
  apply exclude e129 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b130 : excluded e130 := by
  apply exclude e130 [e129]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b129, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b131 : excluded e131 := by
  apply exclude e131 [e126,e127,e128]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b126, b127, b128, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b132 : excluded e132 := by
  apply exclude e132 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b133 : excluded e133 := by
  apply exclude e133 [e112,e113,e114]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b112, b113, b114, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b134 : excluded e134 := by
  apply exclude e134 [e130,e131,e132]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b130, b131, b132, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b135 : excluded e135 := by
  apply exclude e135 [e123,e124]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b123, b124, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b136 : excluded e136 := by
  apply exclude e136 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b137 : excluded e137 := by
  apply exclude e137 [e107]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b107, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b138 : excluded e138 := by
  apply exclude e138 [e118,e133,e134,e135,e136]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b118, b133, b134, b135, b136, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b139 : excluded e139 := by
  apply exclude e139 []
  · decide +kernel
  · simp

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b140 : excluded e140 := by
  apply exclude e140 [e137,e138,e139]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b137, b138, b139, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b141 : excluded e141 := by
  apply exclude e141 [e105,e106]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b105, b106, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem b142 : excluded e142 := by
  apply exclude e142 [e140]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b140, by simp⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem block : excluded e143 := by
  apply exclude e143 [e93,e94,e95,e96,e141,e142]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨b93, b94, b95, b96, b141, b142, by simp⟩

private def baseSet : Finset ℕ := {47}

private lemma residual {X : Finset ℕ} {a : ℕ}
    (large : 262 ≤ a)
    (prime : ∀ p ∈ X, Nat.Prime p ∧ 4 ≤ p ∧ p ∉ insert 5 (insert 7 (insert 11 baseSet)))
    (odd : Odd a)
    (balance : (2^a + 1)*131072*(∏ p ∈ X, (p+1)) = 2^a*162855*(∏ p ∈ X, p)) :
    State 1 [5,7,11,47] 4 31783 162855 X := by
  have ordinary (c : ℕ) (gt : 2 < c) : (∑ p ∈ X, (p+1).factorization c) ≤
      if c = 3 then 1 else if c ∈ X ∨ c ∈ [5,7,11,47] then 1 else 0 := by
    have pp : ∀ p ∈ X, p ≠ 0 := fun p hp => (prime p hp).1.ne_zero
    have np : ∀ p ∈ X, p+1 ≠ 0 := fun p _ => by omega
    have nz : 2^a*54285 ≠ (0:ℕ) := by positivity
    have div : (∏ q ∈ X, (q+1)) ∣ 2^a*54285*(∏ q ∈ X,q) := by
      have d3 : 3 ∣ 2^a + 1 := by
        obtain ⟨k, rfl⟩ := odd
        apply Nat.dvd_of_mod_eq_zero
        rw [pow_add,pow_mul,Nat.add_mod,Nat.mul_mod,Nat.pow_mod]
        norm_num
      apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3)
      rw [show 3 * (2^a*54285*(∏ q ∈ X,q)) = 2^a*162855*(∏ q ∈ X,q) by ring, ← balance]
      exact Nat.mul_dvd_mul (dvd_mul_of_dvd_left d3 _) dvd_rfl
    have h := (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr np)
      (mul_ne_zero nz (prod_ne_zero_iff.mpr pp))).mpr div c
    rw [Nat.factorization_prod np,Nat.factorization_mul nz (prod_ne_zero_iff.mpr pp),
      Nat.factorization_prod pp] at h
    have ep : (∑ p ∈ X, p.factorization c) = if c ∈ X then 1 else 0 := by
      calc
        _ = ∑ p ∈ X, if p = c then 1 else 0 := by
          refine sum_congr rfl fun p hp => ?_
          rw [(prime p hp).1.factorization]
          simp [Finsupp.single_apply]
        _ = _ := by simp
    have value : Nat.factorization (2^a*54285) c = if c = 3 then 1 else if c ∈ [5,7,11,47] then 1 else 0 := by
      rw [show (54285:ℕ) = 7*11*5*47*3 by decide,Nat.factorization_mul (by positivity) (by decide),
        Nat.factorization_pow,Nat.factorization_mul (by decide) (by decide),
        Nat.factorization_mul (by decide) (by decide),Nat.factorization_mul (by decide) (by decide),
        Nat.factorization_mul (by decide) (by decide),Nat.prime_two.factorization,
        (by norm_num : Nat.Prime 7).factorization,(by norm_num : Nat.Prime 11).factorization,
        (by norm_num : Nat.Prime 5).factorization,(by norm_num : Nat.Prime 47).factorization,
        (by norm_num : Nat.Prime 3).factorization]
      simp [Finsupp.single_apply,show 2 ≠ c by omega]
      split_ifs <;> omega
    simp only [Finsupp.finsetSum_apply,Finsupp.add_apply,ep,value] at h
    by_cases mem : c ∈ X
    · have ge := (prime c mem).2.1
      have miss : c ∉ [5,7,11,47] := by
        have ex := (prime c mem).2.2
        simp [baseSet] at ex
        simp; omega
      simpa [mem,miss,show c ≠ 3 by omega] using h
    · simpa [mem] using h
  have cross : ((2:ℚ)^a + 1)*131072*(∏ p ∈ X, A p) = 2^a*162855 := by
    have h : ((2:ℚ)^a + 1)*131072*(∏ p ∈ X, ((p:ℚ)+1)) = 2^a*162855*(∏ p ∈ X,(p:ℚ)) := by
      have z := congrArg (Nat.cast : ℕ → ℚ) balance
      push_cast at z
      exact z
    have pp : (∏ p ∈ X, (p:ℚ)) ≠ 0 := prod_ne_zero_iff.mpr (fun p hp => by
      exact_mod_cast (prime p hp).1.ne_zero)
    apply mul_right_cancel₀ pp
    rw [mul_assoc,← prod_mul_distrib]
    refine Eq.trans ?_ h
    congr 1
    apply prod_congr rfl
    intro p hp
    have pos := (prime p hp).1.pos
    unfold A
    field_simp
  have tern : (∑ p ∈ X, (p+1).factorization 3) ≤ 1 := by simpa using ordinary 3 (by decide)
  have supply (c : ℕ) (gt : 3 < c) : (∑ p ∈ X, (p+1).factorization c) ≤
      if c ∈ X ∨ c ∈ [5,7,11,47] then 1 else 0 := by
    simpa [show c ≠ 3 by omega] using ordinary c (by omega)
  have one (c : ℕ) (gt : 3 < c) : (∑ p ∈ X, (p+1).factorization c) ≤ 1 :=
    (supply c gt).trans (by split <;> decide)
  constructor
  · decide
  · exact tern
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    intro q h
    rcases h with rfl|rfl|rfl|rfl <;> norm_num
  · intro p hp
    obtain ⟨pp,gt,_⟩ := prime p hp
    exact ⟨pp,by omega,by omega⟩
  · intro p hp c pc dv
    by_cases le : c ≤ 3
    · have := pc.two_le
      omega
    have pos := pc.factorization_pos_of_dvd (by omega : p+1 ≠ 0) dv
    have bound := single_le_sum (f := fun q : ℕ => (q+1).factorization c) (fun _ _ => Nat.zero_le _) hp
    refine Or.inr (Or.inr ⟨?_,?_⟩)
    · have choice := supply c (by omega)
      by_contra h
      rw [if_neg h] at choice
      omega
    · intro h
      have := (pc.pow_dvd_iff_le_factorization (by omega : p+1 ≠ 0)).mp h
      have := one c (by omega)
      omega
  · intro p hp q hq c hc dp dq
    have pc : Nat.Prime c ∧ 3 < c := by
      rcases hc with h|h
      · obtain ⟨pr,gt,_⟩ := prime c h
        exact ⟨pr,by omega⟩
      · simp at h
        rcases h with rfl|rfl|rfl|rfl <;> norm_num
    by_contra h
    have bound := one c pc.2
    rw [← add_sum_erase X _ hp] at bound
    have ge := single_le_sum (f := fun t : ℕ => (t+1).factorization c)
      (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨Ne.symm h,hq⟩)
    have := pc.1.factorization_pos_of_dvd (by omega : p+1 ≠ 0) dp
    have := pc.1.factorization_pos_of_dvd (by omega : q+1 ≠ 0) dq
    omega
  · intro p hp
    rcases hp with mem | mem
    · have := (prime p mem).2.1
      omega
    · simp at mem
      omega
  · decide
  · have hp : 0 < ∏ p ∈ X, A p := prod_pos (fun p _ => by unfold A; positivity)
    have eq : (2:ℚ)^a * (131072 * ∏ p ∈ X, A p) < 2^a*162855 := by
      rw [← cross]
      linarith
    have le := (mul_lt_mul_iff_right₀ (by positivity : 0 < (2:ℚ)^a)).mp eq
    norm_num
    linarith
  · have big : (M:ℚ) ≤ (2:ℚ)^a := by
      calc
        _ ≤ (2:ℚ)^150 := by norm_num [M]
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
    have hp : 0 ≤ ∏ p ∈ X, A p := prod_nonneg (fun p _ => by unfold A; positivity)
    have mp : (0:ℚ) < M := by norm_num [M]
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < (2:ℚ)^a)).mp
    have aux := mul_nonneg (sub_nonneg.mpr big) hp
    norm_num [M] at aux
    unfold M
    push_cast
    linarith only [aux,cross]

end FortySeven

open FortySeven

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1.H4 := by
  refine ⟨261, ?_⟩
  intro R prime odd _ _ balance h47 h37 h103 h487 h1951
  by_contra! large
  let e := ∑ x ∈ R, (x+1).factorization 2
  change 261 < e+13 at large
  have incl : baseSet ⊆ R := by simp [baseSet,h47]
  let X := R \ baseSet
  have split (g : ℕ → ℕ) : (∏ p ∈ R, g p) = (∏ p ∈ baseSet, g p) * (∏ p ∈ X, g p) := by
    rw [mul_comm]
    exact (prod_sdiff incl).symm
  have red : (2^(e+13)+1)*131072*(∏ p ∈ X, (p+1)) =
      2^(e+13)*162855*(∏ p ∈ X, p) := by
    change (2^(e+13)+1)*(∏ x ∈ R, (x+1)) = 2^e*10395*(∏ x ∈ R, x) at balance
    rw [split (fun p => p+1),split (fun p => p),pow_add] at balance
    rw [pow_add]
    norm_num [baseSet] at balance
    linarith only [balance]
  have px : ∀ p ∈ X, p.Prime ∧ 4 ≤ p ∧ p ∉ insert 5 (insert 7 (insert 11 baseSet)) := by
    intro p hp
    obtain ⟨mem,miss⟩ := mem_sdiff.mp hp
    obtain ⟨pr,out⟩ := prime p mem
    have := pr.two_le
    simp at out
    refine ⟨pr,by omega,?_⟩
    simp [miss,show p ≠ 11 by omega,show p ≠ 7 by omega,show p ≠ 5 by omega]
  have s := residual large px odd red
  apply block X s
  intro p hp
  obtain ⟨mem,miss⟩ := mem_sdiff.mp hp
  have out := (prime p mem).2
  have absent₁ : p ≠ 37 := fun e => h37 (e ▸ mem)
  have absent₂ : p ≠ 103 := fun e => h103 (e ▸ mem)
  have absent₃ : p ≠ 487 := fun e => h487 (e ▸ mem)
  have absent₄ : p ≠ 1951 := fun e => h1951 (e ▸ mem)
  simp [baseSet] at out miss ⊢
  tauto
