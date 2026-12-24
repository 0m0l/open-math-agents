import OMAStatements.S_mo_428945
import Mathlib

/-!
# Wegner's finite six-neighbor packing, and the remaining regular degrees

Gerd Wegner's 240 equal-ball packing was reported by G. Fejes Tóth and
H. Harborth, *Kugelpackungen mit vorgegebenen Nachbarnzahlen*, Studia Sci.
Math. Hungar. 22 (1987), 79–82, p. 79 and Fig. 1. This file reconstructs
and verifies the published construction; it does not claim a new packing.
https://real-j.mtak.hu/5464/1/StudScientMath_22.pdf#page=85

Construction with unit contact distance (multiply centers by two to use
the registered radius one). Put t=(1+sqrt(5))/2. Take the dodecahedron
with vertices (±t,±t,±t) and signed cyclic permutations of (0,1,t²).
Let n_F run through signed cyclic permutations of (0,t,1); the vertices
on F are those with scalar product t+t². For each v on F put a connector
at v+n_F/sqrt(2). This gives 60 points. For each edge vw shared by F,G
set m=(v+w)/2, u=(w-v)/2, s=n_F+n_G, e=s/(2t). Put points at
m+n_F/sqrt(2) and m+n_G/sqrt(2), and at
m+s/(2sqrt(2))+(±u±e)/2 with the independent signs.
These are the six vertices of an edge-one octahedron; 30 octahedra
give the other 180 points. The finite verification includes all pairs,
not just the prescribed tangencies.

In the coordinate table eight times each Cartesian coordinate has the
form a+b√2+c√5+d√10. The four signed coefficients are packed as
little-endian six-bit fields after adding 32. Points are ordered
lexicographically by their three coefficient-tuples. The auxiliary
17-bit table packs 60000+1000a+1414b+2236c+3162d per coordinate.
Its error is checked before it is used. Distant pairs are separated
by certified rational bounds, whereas every close distinct pair is
kernel-checked for an exact squared distance of 64 in the numerator
basis. Counting all 240 rows gives degree exactly six throughout.
-/

namespace OMA.R_mo_428945_R2

def H1 : Prop := ∃ (n : ℕ) (c : Fin n → OMA.S_mo_428945.Space) (r : Fin n → ℝ),
  0 < n ∧ OMA.S_mo_428945.RegularPacking c r 11

def H2 : Prop := ∃ (n : ℕ) (c : Fin n → OMA.S_mo_428945.Space),
  0 < n ∧ OMA.S_mo_428945.RegularPacking c (fun _ => 1) 7

def H3 : Prop := ∃ (n : ℕ) (c : Fin n → OMA.S_mo_428945.Space),
  0 < n ∧ OMA.S_mo_428945.RegularPacking c (fun _ => 1) 8

namespace Wegner

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem six : ∃ (n : ℕ) (c : Fin n → OMA.S_mo_428945.Space),
    0 < n ∧ OMA.S_mo_428945.RegularPacking c (fun _ => 1) 6 := by
  let Q := ℤ × ℤ × ℤ × ℤ
  let P := Q × Q × Q
  let sub (x y : Q) : Q := (x.1-y.1,x.2.1-y.2.1,x.2.2.1-y.2.2.1,x.2.2.2-y.2.2.2)
  let add (x y : Q) : Q := (x.1+y.1,x.2.1+y.2.1,x.2.2.1+y.2.2.1,x.2.2.2+y.2.2.2)
  let sq (p : Q) : Q :=
   let a:=p.1; let b:=p.2.1; let c:=p.2.2.1; let d:=p.2.2.2
   (a*a+2*b*b+5*c*c+10*d*d,2*a*b+10*c*d,2*a*c+4*b*d,2*a*d+2*b*c)
  let d2 (p q : P) : Q := add (sq (sub p.1 q.1)) (add (sq (sub p.2.1 q.2.1)) (sq (sub p.2.2 q.2.2)))
  let low (x : Q) : ℤ := 1000*x.1 + (1414*x.2.1+min x.2.1 0) +
   (2236*x.2.2.1+min x.2.2.1 0)+(3162*x.2.2.2+min x.2.2.2 0)
  let target : Q := (64,0,0,0)
  let val (x : Q) : ℝ := x.1+x.2.1*Real.sqrt 2+x.2.2.1*Real.sqrt 5+x.2.2.2*(Real.sqrt 2*Real.sqrt 5)
  have sub_val (x y : Q) : val (sub x y)=val x-val y := by
    simp [val,sub];ring
  have add_val (x y : Q) : val (add x y)=val x+val y := by
    simp [val,add];ring
  have sq_val (x : Q) : val (sq x)=(val x)^2 := by
    simp [val,sq]
    ring_nf
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
    ring
  have lower_val (x : Q) : (low x:ℝ)  ≤  1000*val x := by
    have B : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
    have C : (Real.sqrt 5)^2=5 := Real.sq_sqrt (by norm_num)
    have D : (Real.sqrt 2*Real.sqrt 5)^2=10 := by rw[mul_pow,B,C];norm_num
    have h (s : ℝ) (hp:0 ≤ s) (sqv m : ℤ) (hs : s^2=sqv)
        (lb:(m:ℝ)^2 ≤ 1000000*sqv) (hb:(0:ℝ) ≤ m) (ub:1000000*(sqv:ℝ) ≤ ((m:ℝ)+1)^2) :
        (m:ℝ)  ≤  1000*s ∧ 1000*s  ≤  (m:ℝ)+1 := by
      constructor
      · by_contra! hlt
        have hh := mul_pos (sub_pos.mpr hlt) (show 0 < (m:ℝ)+1000*s by linarith)
        nlinarith only [hh,lb,hs]
      · by_contra! hlt
        have hh := mul_pos (sub_pos.mpr hlt) (show 0 < 1000*s+((m:ℝ)+1) by linarith)
        nlinarith only [hh,ub,hs]
    have bb := h _ (Real.sqrt_nonneg 2) 2 1414 B (by norm_num) (by norm_num) (by norm_num)
    have cc := h _ (Real.sqrt_nonneg 5) 5 2236 C (by norm_num) (by norm_num) (by norm_num)
    have dd := h _ (mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg 5)) 10 3162 D
      (by norm_num) (by norm_num) (by norm_num)
    have weighted (t : ℤ) (lb : ℤ) (s : ℝ) (L:(lb:ℝ) ≤ 1000*s) (U:1000*s ≤ (lb:ℝ)+1) :
        ((lb*t+min t 0 : ℤ):ℝ) ≤ 1000*((t:ℝ)*s) := by
      by_cases hz:0 ≤ t
      · rw[min_eq_right hz];push_cast; nlinarith [mul_le_mul_of_nonneg_right L (show 0 ≤ (t:ℝ) by exact_mod_cast hz)]
      · have tz:t ≤ 0:=by omega
        rw[min_eq_left tz];push_cast;nlinarith [mul_le_mul_of_nonpos_right U (show (t:ℝ) ≤ 0 by exact_mod_cast tz)]
    have l:=weighted x.2.1 1414 _ bb.1 bb.2;have m:=weighted x.2.2.1 2236 _ cc.1 cc.2
    have r:=weighted x.2.2.2 3162 _ dd.1 dd.2
    simp only [low,Int.cast_add,Int.cast_mul,Int.cast_ofNat,val] at *
    linarith
  let pos (x : P) : EuclideanSpace ℝ (Fin 3) := !₂[val x.1/4,val x.2.1/4,val x.2.2/4]
  have distance (x y : P) : 16*(dist (pos x) (pos y))^2 = val (d2 x y) := by
    rw[EuclideanSpace.dist_sq_eq]
    simp [d2,add_val,sq_val,sub_val,Fin.sum_univ_succ,Real.dist_eq,pos]
    ring
  let minus (q : Q) : Q := ((-q.1),(-q.2.1),(-q.2.2.1),(-q.2.2.2))
  have neg_val (q : Q) : val (minus q)= -val q := by simp [val,minus];ring
  let box (q : Q) (t : ℤ) : Bool := decide (t-60040 ≤ low q ∧ low (minus q) ≥ 59960-t)
  have bound_box (q : Q) (t : ℤ) (h : box q t = true) :
       |(t:ℝ)-60000-1000*val q| ≤ 40 := by
    have b : t-60040 ≤ low q ∧ 59960-t ≤ low (minus q) := of_decide_eq_true h
    have L := lower_val q
    have U := lower_val (minus q)
    rw [neg_val] at U
    have hh : (t:ℝ)-60040 ≤ (low q:ℝ) := by exact_mod_cast b.1
    have hh' : 59960-(t:ℝ) ≤ (low (minus q):ℝ) := by exact_mod_cast b.2
    rw [abs_le]
    constructor <;> linarith
  let Z3 := ℤ × ℤ × ℤ
  let sqA (s t : Z3) : ℤ := (s.1-t.1)^2+(s.2.1-t.2.1)^2+(s.2.2-t.2.2)^2
  let apos (s : Z3) : EuclideanSpace ℝ (Fin 3) :=
    !₂[((s.1:ℝ)-60000)/4000,((s.2.1:ℝ)-60000)/4000,((s.2.2:ℝ)-60000)/4000]
  have approx_close (p : P) (s : Z3) (a : box p.1 s.1 = true)
      (b : box p.2.1 s.2.1 = true) (c : box p.2.2 s.2.2 = true) :
      dist (pos p) (apos s) ≤ 1/50 := by
    have coord (q : Q) (t : ℤ) (eq : box q t = true) :
        (val q/4 - ((t:ℝ)-60000)/4000)^2 ≤ (1/100:ℝ)^2 := by
      obtain ⟨hl,hu⟩:=abs_le.mp (bound_box q t eq)
      have h : |val q/4 - ((t:ℝ)-60000)/4000| ≤ 1/100 := by rw[abs_le];constructor <;> linarith
      have := sq_le_sq₀ (abs_nonneg (val q/4 - ((t:ℝ)-60000)/4000)) (by norm_num : (0:ℝ) ≤ 1/100)
      simpa only [sq_abs] using this.mpr h
    have h : (dist (pos p) (apos s))^2 =
        (val p.1/4-((s.1:ℝ)-60000)/4000)^2+
        ((val p.2.1/4-((s.2.1:ℝ)-60000)/4000)^2+(val p.2.2/4-((s.2.2:ℝ)-60000)/4000)^2) := by
      rw [EuclideanSpace.dist_sq_eq]
      simp [pos,apos,Fin.sum_univ_succ,Real.dist_eq]
    apply (sq_le_sq₀ (dist_nonneg : 0 ≤ dist (pos p) (apos s)) (by norm_num : (0:ℝ) ≤ 1/50)).mp
    linarith only [h,coord _ _ a,coord _ _ b,coord _ _ c]
  have distant (p q : P) (s t : Z3)
      (bp:dist (pos p) (apos s) ≤ 1/50) (bq:dist (pos q) (apos t) ≤ 1/50)
      (far : 75000000 ≤ sqA s t) : 2 < dist (pos p) (pos q) := by
    have f : (sqA s t:ℝ) = 16000000*(dist (apos s) (apos t))^2 := by
      rw [EuclideanSpace.dist_sq_eq]
      simp [sqA,apos,Fin.sum_univ_succ,Real.dist_eq]
      ring
    have hf : (75000000:ℝ) ≤ sqA s t := by exact_mod_cast far
    have hl : (21/10:ℝ) < dist (apos s) (apos t) := by
      by_contra! h
      have hh := mul_self_le_mul_self (dist_nonneg : 0 ≤ dist (apos s) (apos t)) h
      nlinarith only [hh,f,hf]
    rw[dist_comm (pos p) (apos s)] at bp
    linarith [dist_triangle (apos s) (pos p) (apos t), dist_triangle (pos p) (pos q) (apos t)]
  let data : ℕ := 319252793671106656244610367983489121046366200172186148257266136250593031751863888209031360795274836220140923864292095169306957198075720253730578291189599981975367716452833399383240214128914333067299866107938989412221365336213971631260681319241424954223261333348375729381922708948508481478872573030131744539263984590832682431984552640911121635590803471679902097323870148165641603016425188649132595716999257245264293265032900426638976502366856411058508220052545637025376187669178255528023393253642019700533870964410411455452478185237103628730814701488717807247955550104397706907085980887914507054547930980115954418928402640943338677426781034658470846887413548730913901618348460220624463467302201472981243103793149939172618694930701735093703480432141180355938553100855050575992414218110770020606121750637333583933163383421974846941900519530742436615463938787606841391256204067975611228007957522177858868198792748665632275075438218791722857891618068063185516465753009445667794598488893216161473580065228714007963068514899902498105702584905829072358600620229862450536425587489665620777110949028735995561745726653775996491044605906033223374215362744489317678918036020601890132519734434584079013891451491502744441710720408636127388810187391090838905634728754277595206703300433520977847781823931806044227861387200673864565298371269725200968385914517958467186302022406349677796519825433834625573982413520265576618379975438208924939874682166484301916655046398845686363538538700192988394704163823261769640081999664629498589944603185355504168419369156405078803113347749674270796883659038206826928818512394739076950753004945903512827429253910585455462168851887686530169150571299998210172192166751083775639061860991989762436632307110658222696287848056749324088397652745912476126957015725046878634839450541032258447124799111737703341741399355771758196462815635125622937492029747783317494883959116639458516193632442047152721096090883416514796911486083677049465855648584335632067427640158661745147920030088482428252018544895434061254359582574670615054684063219451750086903983926923025689524191920591307774336504435481721014204704663719169536579696035007012509813568260097268834984986543188246427261029415238851396603848104882047465608520291223098420748655367500517328582470874441983166109442611310682494022187067275223200088075257532121541598942926962636028382239958325967731496178663161081301932872914516724937999773143994306250087440381803539103635534109072073420299288489157378288857245862634919783400319773165299069644502452535825416946422341568364353721166529801502766844108351744069991039727244092222518417167649611823177548494374319213581563147311713543960133465039102567299944473352427018493692840340144194650887836400895312892926353409861009510084067319343520562851343289282719530771426743996609582014738248660674854888842339997990403649013556150572785256984111593020781271536535947014520040593715750952097245061069377547874226854601775251247083385421310962419653343962738758419588053607842061517206179376367305868699887027305378230148089462262043862864521308673785777815630307783073658069403024601772865072957317729449088986713254662068946780799939316244094711905405540236468334402657232567389438510076119969530876505269529855514310831850225913365608234494727339784243341209438600005565771636456105323712021262325271362452633641664276183241333608874518898273852487772763563386344280450387431882448969740698659942971389835918016341925088604447245703019304421452125674069234341025131857945799661639851231193907936042107156632170366930154025283821609023222376244687307650398653327655469646000806237244570481158801379760884519651723039846116569723086242548463017303145368419933594572204000514778664508040459824760911313781665482931183858190302208248541929419571100034930245495472746906060351064481249117594908703246039301422928417066483236608916014539452405200372639337258417352410177466155012016544113149350175514767104504515436869053024462686280817605893729759959951474956300888608914874195938162286571852629230595756745168484188540144576806125591494721119383347876972706874902996808837984050061064311888712452932024865780284445081534527947144393585377059530258607441665569730589665550797742014847468492319283762859076007464294780358184365728469212474089269430489443009623308898624525142211952661192144842154275992989309537400710954004976347730116428522292753607087705496656306458113206481649455507034681758140359863021620855657565425705776578474870940454690912659057728783644112262635651767024586957170172881263408134063727623007384806154661186573542446860274685236911913057338581046640706309127305560733464952378844104630903965743632302884722401560415236356954291814649436379582889649858459256639883305871448755029810332498274418921485560440077102744401083530126096496701132167756605704696663470420427397483651999171407733805164542077635241329432371856591404241998871210434104298411440366475961578303738627624435510103508990162120600258629758256779628624908312084988712485739459885713576085433672311120987184300263015945710545995079047485037520401529657458332594730511616725855448463162073831135247141966728744239747888048812638016660806838999694785736926493208351831656642875151150229353703917659125179860880
  let adata : ℕ := 1976150793880159716531853145536459483846137870580799638364413548162601619804215795871218953897916464462273342280632622954900231517888061686070905082589666661501434743268925279040036480785891454869169578851857931704458019377396271235246856303444048146067219517214529294559968951168576365511299835961019485217464563816754998747067446137133989812315469127315787549525737266336080528347708248230817861693403137228077217833945486884166098081312912525139818362375704098390933763619063493268607352874166873161202218427094729867462616309792145101764471237096550487255620137952050865868745243006403664808728094598403905500333715440402684504207680889227507188898944999461266923172660576944087173669724750957478773725874064593331857276513180165273602747525250982653618308908735274464025299142810016221087150929757305079935287243952143645753902147544788075508637743430755382279131565447533932118989760322109537200243508827909612271868008181513946538647131238169284128491791502880518256303494487231897465301883340375685882073973103136180249213082383756554539816563184505917287977036584782531465528482954898868886259780922458494260575705161590130328944939867575326620859911958401250918615151561316441315894372353232524910137371171693397887160629050663809339178309035818977508187094501006202301853534802770112404556716590912472148509322000190148942040445468370257393151543781834446256653019879503586519897562645371667038564381798159762319342536243959032670580971702599710876128726698202224125718866038513404627295803868424866016950750386797082012584988802621524781428298556747999432998674728481387111916746981912300486011819029635342078880846616154626192935438746265793316769345175633108094843321733516596314286514062441428967000123736639986063507750131009823855078040870130256374442910938432999991995274559158683165641604739798735180535984988864667860198864886636099283452904502286228865586092689096873660748333100842433797174084544453317580460134685813177689207873756597287020979580550112228900508572548017499731846978468061374509689822153826027896551495937844472462228814991731960734297041394807398577579932918649146801343163714779554788165791344082270308509665435151481887527424852379656720410933661137979487800618676727334796366920971898244872827182400810927598183609750320320205267959291970186361258621931856411676485219715304884590048596962189514256164474584595853741643008522381544628054666151527003009775156280451318979908862247572926208914333965998425486717529488803278085074221146695443472706950923830452560738182190516260833924157198113020703773072299940455567590726357219561867389108293391551867123648967789576126804479706917788770963193349764112965933962488232417129580461036918737844488180717361047880425165319184216918469512804003482167188752192987911855639974636699351615675414880426328537553402772707138780472516335033260365195975205653724801908238273219584386302708409565273399577577899767160147407398545617648564589729955048600900630207631625110840994866380291030317020683211706780264334422445880664135127563653357606641120438035924107693979741651982779343337185193699840474455913246354768006446151401933103091484662861592114810133468505377555465223833971212578622985971745858114277429112542928171691815517288620451584954585170126198699054619282872690041590027354105096436915965547652297528782983614127120031698291232213964288994979951267689852627930179532589274959047732570403426129378295430737982879574456339403076643863156559876201325754643535918358063814802294819281289035501734518918224976155246499364026537319635552116111472973346920196136871760079072664586733026870183280213911883689767327683679640193708514886510008745665878785383409065702786030994375467679597603904841008
  let unpack (n k : ℕ) : ℤ := ((n >>> (6*k)) % 64:ℕ) - (32:ℤ)
  let up4 (n k : ℕ) : Q := (unpack n k, unpack n (k+1), unpack n (k+2), unpack n (k+3))
  let loc (i : ℕ) : P :=
   let n:=data >>> (72*i)
   (up4 n 0,up4 n 4,up4 n 8)
  let ap3 (i : ℕ) : ℤ × ℤ × ℤ :=
   let n:=adata >>> (51*i)
   ((n%131072:ℕ),((n>>>17)%131072:ℕ),((n>>>34)%131072:ℕ))
  let near (i j : ℕ) : Bool :=
   let p:=ap3 i;let q:=ap3 j
   decide ((p.1-q.1)^2+(p.2.1-q.2.1)^2+(p.2.2-q.2.2)^2 < (75000000:ℤ))
  let ok (i j : ℕ) : Bool := if i==j || !(near i j) then true else d2 (loc i) (loc j)==target
  let row (i : ℕ) : Bool := (List.range 240).all (ok i) &&
   (List.finRange 240).countP (fun j => i != j.val && near i j.val) == 6
  let goodbox (i : ℕ) : Bool :=
   let p:=loc i; let t:=ap3 i
   box p.1 t.1 && box p.2.1 t.2.1 && box p.2.2 t.2.2
  have realize
      (bounds : ∀ i : Fin 240, goodbox i.val = true)
      (checks : ∀ i : Fin 240, row i.val = true) :
      ∃ (n : ℕ) (c : Fin n → EuclideanSpace ℝ (Fin 3)), 0<n ∧ OMA.S_mo_428945.RegularPacking c (fun _=>1) 6 := by
    let c (i : Fin 240) := pos (loc i.val)
    have bd (i : Fin 240) : dist (c i) (apos (ap3 i.val)) ≤ 1/50 := by
      have h:=bounds i
      simp only [goodbox,Bool.and_eq_true] at h
      exact approx_close _ _ h.1.1 h.1.2 h.2
    have info (i:Fin 240) : (∀ j:Fin 240, ok i.val j.val = true) ∧
          (List.finRange 240).countP (fun j => i.val != j.val && near i.val j.val)=6 := by
      have hr:=checks i
      simp only [row,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at hr
      exact ⟨fun j=>hr.1 j.val (List.mem_range.mpr j.isLt),hr.2⟩
    have eqU (i j : Fin 240) (ne : i≠j) (touch : near i.val j.val = true) :
        dist (c i) (c j)=2 := by
      have neq : i.val ≠ j.val := fun h=>ne (Fin.ext h)
      have h := (info i).1 j
      have pp : d2 (loc i.val) (loc j.val)=target := by simpa [ok,touch,neq] using h
      have d:=distance (loc i.val) (loc j.val)
      rw [pp] at d
      norm_num [val,target] at d
      dsimp [c]
      nlinarith only [d,(dist_nonneg : 0 ≤ dist (pos (loc i.val)) (pos (loc j.val)))]
    have gtU (i j:Fin 240) (far : near i.val j.val = false) : 2 < dist (c i) (c j) := by
      apply distant _ _ _ _ (bd i) (bd j)
      simpa [near,sqA] using far
    refine ⟨240,c,by decide,?_,?_,?_⟩
    · intro _;norm_num
    · intro i j ne
      cases t:near i.val j.val with
      | false => norm_num; exact (gtU i j t).le
      | true => rw[eqU i j ne t];norm_num
    · intro i
      let pred (j:Fin 240) := i.val != j.val && near i.val j.val
      have eq : OMA.S_mo_428945.neighbors c (fun _=>1) i = Finset.univ.filter (fun j => pred j = true) := by
        ext j
        simp only [OMA.S_mo_428945.neighbors,Finset.mem_filter,Finset.mem_univ,true_and,pred,
          Bool.and_eq_true,bne_iff_ne,ne_eq]
        constructor
        · rintro ⟨ne,d⟩
          have hne:i.val≠j.val :=fun h=>ne (Fin.ext h)
          refine ⟨hne,?_⟩
          cases hh:near i.val j.val with
          | false => have g:=gtU i j hh;norm_num at d;linarith
          | true => rfl
        · rintro ⟨n,t⟩
          have ne:i≠j := fun h=>n (congrArg Fin.val h)
          rw[eqU i j ne t]; exact ⟨ne,by norm_num⟩
      rw [eq]
      have count: (Finset.univ.filter (fun j => pred j = true)).card = (List.finRange 240).countP pred := by
        have h := @List.Nodup.card_eq_countP (Fin 240) _ (List.finRange 240) (fun j=>pred j = true) _ (List.nodup_finRange _)
        simpa using h
      rw [count]
      exact (info i).2
  apply realize
  · have H : (List.range 240).all goodbox = true := by decide +kernel
    exact fun i => List.all_eq_true.mp H i.val (List.mem_range.mpr i.isLt)
  · intro i
    have usepage (off : ℕ) (lower : off ≤ i.val) (upper : i.val < off+8) (good : (List.range 8).all (fun t => row (off+t)) = true) : row i.val = true := by
      have g := List.all_eq_true.mp good (i.val-off) (List.mem_range.mpr (by omega))
      simpa only [Nat.add_sub_of_le lower] using g
    by_cases h0 : i.val < 8
    · apply usepage 0 (by omega) h0
      exact (by decide +kernel : (List.range 8).all (fun t => row (0+t)) = true)
    by_cases h8 : i.val < 16
    · apply usepage 8 (by omega) h8
      exact (by decide +kernel : (List.range 8).all (fun t => row (8+t)) = true)
    by_cases h16 : i.val < 24
    · apply usepage 16 (by omega) h16
      exact (by decide +kernel : (List.range 8).all (fun t => row (16+t)) = true)
    by_cases h24 : i.val < 32
    · apply usepage 24 (by omega) h24
      exact (by decide +kernel : (List.range 8).all (fun t => row (24+t)) = true)
    by_cases h32 : i.val < 40
    · apply usepage 32 (by omega) h32
      exact (by decide +kernel : (List.range 8).all (fun t => row (32+t)) = true)
    by_cases h40 : i.val < 48
    · apply usepage 40 (by omega) h40
      exact (by decide +kernel : (List.range 8).all (fun t => row (40+t)) = true)
    by_cases h48 : i.val < 56
    · apply usepage 48 (by omega) h48
      exact (by decide +kernel : (List.range 8).all (fun t => row (48+t)) = true)
    by_cases h56 : i.val < 64
    · apply usepage 56 (by omega) h56
      exact (by decide +kernel : (List.range 8).all (fun t => row (56+t)) = true)
    by_cases h64 : i.val < 72
    · apply usepage 64 (by omega) h64
      exact (by decide +kernel : (List.range 8).all (fun t => row (64+t)) = true)
    by_cases h72 : i.val < 80
    · apply usepage 72 (by omega) h72
      exact (by decide +kernel : (List.range 8).all (fun t => row (72+t)) = true)
    by_cases h80 : i.val < 88
    · apply usepage 80 (by omega) h80
      exact (by decide +kernel : (List.range 8).all (fun t => row (80+t)) = true)
    by_cases h88 : i.val < 96
    · apply usepage 88 (by omega) h88
      exact (by decide +kernel : (List.range 8).all (fun t => row (88+t)) = true)
    by_cases h96 : i.val < 104
    · apply usepage 96 (by omega) h96
      exact (by decide +kernel : (List.range 8).all (fun t => row (96+t)) = true)
    by_cases h104 : i.val < 112
    · apply usepage 104 (by omega) h104
      exact (by decide +kernel : (List.range 8).all (fun t => row (104+t)) = true)
    by_cases h112 : i.val < 120
    · apply usepage 112 (by omega) h112
      exact (by decide +kernel : (List.range 8).all (fun t => row (112+t)) = true)
    by_cases h120 : i.val < 128
    · apply usepage 120 (by omega) h120
      exact (by decide +kernel : (List.range 8).all (fun t => row (120+t)) = true)
    by_cases h128 : i.val < 136
    · apply usepage 128 (by omega) h128
      exact (by decide +kernel : (List.range 8).all (fun t => row (128+t)) = true)
    by_cases h136 : i.val < 144
    · apply usepage 136 (by omega) h136
      exact (by decide +kernel : (List.range 8).all (fun t => row (136+t)) = true)
    by_cases h144 : i.val < 152
    · apply usepage 144 (by omega) h144
      exact (by decide +kernel : (List.range 8).all (fun t => row (144+t)) = true)
    by_cases h152 : i.val < 160
    · apply usepage 152 (by omega) h152
      exact (by decide +kernel : (List.range 8).all (fun t => row (152+t)) = true)
    by_cases h160 : i.val < 168
    · apply usepage 160 (by omega) h160
      exact (by decide +kernel : (List.range 8).all (fun t => row (160+t)) = true)
    by_cases h168 : i.val < 176
    · apply usepage 168 (by omega) h168
      exact (by decide +kernel : (List.range 8).all (fun t => row (168+t)) = true)
    by_cases h176 : i.val < 184
    · apply usepage 176 (by omega) h176
      exact (by decide +kernel : (List.range 8).all (fun t => row (176+t)) = true)
    by_cases h184 : i.val < 192
    · apply usepage 184 (by omega) h184
      exact (by decide +kernel : (List.range 8).all (fun t => row (184+t)) = true)
    by_cases h192 : i.val < 200
    · apply usepage 192 (by omega) h192
      exact (by decide +kernel : (List.range 8).all (fun t => row (192+t)) = true)
    by_cases h200 : i.val < 208
    · apply usepage 200 (by omega) h200
      exact (by decide +kernel : (List.range 8).all (fun t => row (200+t)) = true)
    by_cases h208 : i.val < 216
    · apply usepage 208 (by omega) h208
      exact (by decide +kernel : (List.range 8).all (fun t => row (208+t)) = true)
    by_cases h216 : i.val < 224
    · apply usepage 216 (by omega) h216
      exact (by decide +kernel : (List.range 8).all (fun t => row (216+t)) = true)
    by_cases h224 : i.val < 232
    · apply usepage 224 (by omega) h224
      exact (by decide +kernel : (List.range 8).all (fun t => row (224+t)) = true)
    apply usepage 232 (by omega) (by omega)
    exact (by decide +kernel : (List.range 8).all (fun t => row (232+t)) = true)

end Wegner

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_428945.main := by
  intro h11 h7 h8
  refine ⟨h11, ?_⟩
  intro k lo hi
  interval_cases k
  · exact Wegner.six
  · exact h7
  · exact h8

end OMA.R_mo_428945_R2
