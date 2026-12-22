import OMAStatements.S_oeis_a314070

namespace OMA.S_oeis_a314070

abbrev V := ℤ × ℤ × Fin 24

def tget (T B off k : ℕ) : ℤ := ((T >>> (B * k) % 2 ^ B : ℕ) : ℤ) - (off : ℤ)

def CcT (s : ℕ) : ℕ :=
  match s with
  | 0 => 425617404300
  | 1 => 609602470950
  | 2 => 574170073125
  | 3 => 609637073925
  | 4 => 538703072325
  | 5 => 574135470150
  | 6 => 391293350250
  | 7 => 426725748075
  | 8 => 573027126375
  | 9 => 426760351050
  | 10 => 537594728550
  | 11 => 462192748875
  | 12 => 537560125575
  | 13 => 502127727750
  | 14 => 427868694825
  | 15 => 463301092650
  | 16 => 536451781800
  | 17 => 463335695625
  | 18 => 501019383975
  | 19 => 498768093450
  | 20 => 500984781000
  | 21 => 465552383175
  | 22 => 464444039400
  | 23 => 499876437225
  | _ => 0

def Ac (i : Fin 8) : ℤ := tget 379080 3 2 i.val
def Bc (i : Fin 8) : ℤ := tget 645069471750 5 12 i.val
def Cc (s : Fin 24) (i : Fin 8) : ℤ := tget (CcT s.val) 5 12 i.val

def pot (v : V) (i : Fin 8) : ℤ := Ac i * v.1 + Bc i * v.2.1 + Cc v.2.2 i

def F (v : V) : ℤ := max (max (max (max (max (max (max (pot v 0) (pot v 1)) (pot v 2)) (pot v 3)) (pot v 4)) (pot v 5)) (pot v 6)) (pot v 7)

theorem le_F0 (v : V) : pot v 0 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_refl _)))))))
theorem le_F1 (v : V) : pot v 1 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))))
theorem le_F2 (v : V) : pot v 2 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))))
theorem le_F3 (v : V) : pot v 3 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))
theorem le_F4 (v : V) : pot v 4 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))
theorem le_F5 (v : V) : pot v 5 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
theorem le_F6 (v : V) : pot v 6 ≤ F v := le_max_of_le_left (le_max_right _ _)
theorem le_F7 (v : V) : pot v 7 ≤ F v := le_max_right _ _

theorem le_F (v : V) (i : Fin 8) : pot v i ≤ F v := by
  fin_cases i
  exacts [le_F0 v, le_F1 v, le_F2 v, le_F3 v, le_F4 v, le_F5 v, le_F6 v, le_F7 v]

theorem F_le (v : V) (t : ℤ) (h0 : pot v 0 ≤ t) (h1 : pot v 1 ≤ t) (h2 : pot v 2 ≤ t) (h3 : pot v 3 ≤ t) (h4 : pot v 4 ≤ t) (h5 : pot v 5 ≤ t) (h6 : pot v 6 ≤ t) (h7 : pot v 7 ≤ t) : F v ≤ t :=
  max_le (max_le (max_le (max_le (max_le (max_le (max_le (h0) h1) h2) h3) h4) h5) h6) h7

theorem F_le_all (v : V) (t : ℤ) (h : ∀ i, pot v i ≤ t) : F v ≤ t :=
  F_le v t (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7)

theorem max_ex {v : V} {a b : ℤ} (ha : ∃ i, a = pot v i) (hb : ∃ i, b = pot v i) :
    ∃ i, max a b = pot v i := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem exists_F (v : V) : ∃ i, F v = pot v i := max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (⟨0, rfl⟩) ⟨1, rfl⟩) ⟨2, rfl⟩) ⟨3, rfl⟩) ⟨4, rfl⟩) ⟨5, rfl⟩) ⟨6, rfl⟩) ⟨7, rfl⟩

theorem cls (P : Fin 24 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11) (h12 : P 12) (h13 : P 13) (h14 : P 14) (h15 : P 15) (h16 : P 16) (h17 : P 17) (h18 : P 18) (h19 : P 19) (h20 : P 20) (h21 : P 21) (h22 : P 22) (h23 : P 23) : ∀ s, P s := by
  intro s
  fin_cases s
  exacts [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23]

def dl (e : Fin 24 × Fin 24 × ℤ × ℤ) (j : Fin 8) : ℤ := Ac j * e.2.2.1 + Bc j * e.2.2.2 + Cc e.2.1 j - Cc e.1 j

theorem E_step : ∀ e ∈ E, ∀ j : Fin 8, dl e j ≤ 1 ∧ -dl e j ≤ 1 := by decide +kernel

theorem E_move : ∀ e ∈ E, e.2.2.1 ≠ 0 ∨ e.2.2.2 ≠ 0 ∨ e.1 ≠ e.2.1 := by decide +kernel

theorem adj_of_mem (e : Fin 24 × Fin 24 × ℤ × ℤ) (he : e ∈ E) (x y : ℤ) :
    G.Adj (x, y, e.1) (x + e.2.2.1, y + e.2.2.2, e.2.1) := by
  rw [G, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl ⟨e, he, rfl, rfl, rfl, rfl⟩⟩
  intro h
  simp only [Prod.mk.injEq] at h
  rcases E_move e he with h' | h' | h' <;> omega

theorem shift (x y : ℤ) (e : Fin 24 × Fin 24 × ℤ × ℤ) (j : Fin 8) :
    pot (x + e.2.2.1, y + e.2.2.2, e.2.1) j = pot (x, y, e.1) j + dl e j := by
  simp only [pot, dl]; ring

theorem lip (u w : V) (h : G.Adj u w) : F w ≤ F u + 1 := by
  rw [G, SimpleGraph.fromRel_adj] at h
  obtain ⟨-, h | h⟩ := h
  · obtain ⟨e, he, h1, h2, h3, h4⟩ := h
    obtain ⟨x, y, s⟩ := u; obtain ⟨x', y', s'⟩ := w
    simp only at h1 h2 h3 h4; subst h1 h2 h3 h4
    apply F_le_all; intro j
    have hs := (E_step e he j).1; have hu := le_F (x, y, e.1) j
    rw [shift x y e j]; omega
  · obtain ⟨e, he, h1, h2, h3, h4⟩ := h
    obtain ⟨x, y, s⟩ := w; obtain ⟨x', y', s'⟩ := u
    simp only at h1 h2 h3 h4; subst h1 h2 h3 h4
    apply F_le_all; intro j
    have hs := (E_step e he j).2; have hu := le_F (x + e.2.2.1, y + e.2.2.2, e.2.1) j
    rw [shift x y e j] at hu; omega

theorem step_down (v w : V) (hadj : G.Adj v w) (h : ∀ j, pot w j ≤ F v - 1) : F w + 1 = F v := by
  have hw := F_le_all w (F v - 1) h; have hl := lip w v hadj.symm; omega

theorem pair_of {a f b : ℤ} (hl : a ≤ f) (hf : f = b) : a ≤ b + 0 := by omega
theorem bound_of {r f b : ℤ} (hr : r < f) (hf : f = b) : r + 1 ≤ b := by omega
theorem not_pair2 {a b : ℤ} (h : ¬ a ≤ b + (-2)) : b ≤ a + 1 := by omega

theorem farkas (x y : ℤ) (s : Fin 24) (a1 b1 a2 b2 a3 b3 i0 : Fin 8) (t1 t2 t3 r l1 l2 l3 l0 : ℤ)
    (hc : 0 ≤ l1 ∧ 0 ≤ l2 ∧ 0 ≤ l3 ∧ 0 ≤ l0 ∧
      l1 * (Ac a1 - Ac b1) + l2 * (Ac a2 - Ac b2) + l3 * (Ac a3 - Ac b3) - l0 * Ac i0 = 0 ∧
      l1 * (Bc a1 - Bc b1) + l2 * (Bc a2 - Bc b2) + l3 * (Bc a3 - Bc b3) - l0 * Bc i0 = 0 ∧
      0 < l1 * (Cc s a1 - Cc s b1 - t1) + l2 * (Cc s a2 - Cc s b2 - t2) +
        l3 * (Cc s a3 - Cc s b3 - t3) + l0 * (r - Cc s i0))
    (h1 : pot (x, y, s) a1 ≤ pot (x, y, s) b1 + t1) (h2 : pot (x, y, s) a2 ≤ pot (x, y, s) b2 + t2)
    (h3 : pot (x, y, s) a3 ≤ pot (x, y, s) b3 + t3) (h0 : r ≤ pot (x, y, s) i0) : False := by
  obtain ⟨hl1, hl2, hl3, hl0, hx, hy, hk⟩ := hc
  have e1 := mul_le_mul_of_nonneg_left h1 hl1
  have e2 := mul_le_mul_of_nonneg_left h2 hl2
  have e3 := mul_le_mul_of_nonneg_left h3 hl3
  have e0 := mul_le_mul_of_nonneg_left h0 hl0
  have hx' : (l1 * (Ac a1 - Ac b1) + l2 * (Ac a2 - Ac b2) + l3 * (Ac a3 - Ac b3) - l0 * Ac i0) * x = 0 := by rw [hx, zero_mul]
  have hy' : (l1 * (Bc a1 - Bc b1) + l2 * (Bc a2 - Bc b2) + l3 * (Bc a3 - Bc b3) - l0 * Bc i0) * y = 0 := by rw [hy, zero_mul]
  simp only [pot] at e1 e2 e3 e0
  nlinarith [e1, e2, e3, e0, hx', hy', hk]

def fd (i j : Fin 8) (f : ℕ) : ℤ := tget 10477883790827984469824043603419531824993922185848983486858544104368635339280643550416404306794734844901098620265927528030528840006190974899500169777004924389472190049219750716038619906582091502787779292380513222308760449915390707639257424431431971609680469758093677034557643139752574679345077956640379540489884772312610004285977579944906606138878789613467900556577619449346200307886716612799323116821548771926547448927896140116282095882031626368426212695745200276078465908020038101489205631706380966894204451870763448257050855382008168045397789194480548577280 5 0 ((i.val * 8 + j.val) * 6 + f)
def fk1 (i j : Fin 8) : Fin 8 := ⟨(fd i j 0).toNat % 8, Nat.mod_lt _ (by norm_num)⟩
def fk2 (i j : Fin 8) : Fin 8 := ⟨(fd i j 1).toNat % 8, Nat.mod_lt _ (by norm_num)⟩
def fm1 (i j : Fin 8) : ℤ := fd i j 2
def fm2 (i j : Fin 8) : ℤ := fd i j 3
def fm0 (i j : Fin 8) : ℤ := fd i j 4
def fmj (i j : Fin 8) : ℤ := fd i j 5

def srcv (p : ℕ) : ℕ := (tget 3078672837438633342700736242196552699503504268718274423554547819472664863244850831699684371828091208757122552680805535050740127750867657178903257538169735847605666800401281821179904 5 0 p).toNat
def dlv (p : ℕ) (j : Fin 8) : ℤ := tget 2464361674322600616200684767830056275928562629005055925560090163744105912803511700645067132305228791135493902545945740900353493789551904628967686971958187794066773101878210827629169632542302980009636457992277974323815206241819762392437127497090504641197027727328163602643100253745319746406582955382171007960519605918359295543216218677713457537770299380974985136109130984892801074485496025149658724849295710002017583425307681218604429083470434520000624883652677220694101137249275628782275492937470894248322711573000857807241411172276917623240756713462546759908598410953533030825 2 1 (p * 8 + j.val)

def nxt (i : Fin 8) : Fin 8 := ⟨(i.val + 1) % 8, Nat.mod_lt _ (by norm_num)⟩
def prv (i : Fin 8) : Fin 8 := ⟨(i.val + 7) % 8, Nat.mod_lt _ (by norm_num)⟩
def nonadj (i j : Fin 8) : Prop := j ≠ i ∧ j ≠ nxt i ∧ j ≠ prv i
instance : DecidableRel nonadj := fun i j => by unfold nonadj; infer_instance

def farXY (i j : Fin 8) : Bool :=
  decide (0 ≤ fm1 i j ∧ 0 ≤ fm2 i j ∧ 0 ≤ fmj i j ∧ 0 ≤ fm0 i j ∧
    fm1 i j * (Ac (fk1 i j) - Ac i) + fm2 i j * (Ac (fk2 i j) - Ac i) + fmj i j * (Ac i - Ac j) - fm0 i j * Ac i = 0 ∧
    fm1 i j * (Bc (fk1 i j) - Bc i) + fm2 i j * (Bc (fk2 i j) - Bc i) + fmj i j * (Bc i - Bc j) - fm0 i j * Bc i = 0)

def farC (s : Fin 24) (i j : Fin 8) : Bool :=
  decide (0 < fm1 i j * (Cc s (fk1 i j) - Cc s i - 0) + fm2 i j * (Cc s (fk2 i j) - Cc s i - 0) +
    fmj i j * (Cc s i - Cc s j - 1) + fm0 i j * (5 - Cc s i))

def dlOK : Bool :=
  (List.range 120).all fun p => decide (srcv p = (E.getD p (0, 0, 0, 0)).1.val) &&
    (List.finRange 8).all fun j => decide (dlv p j = dl (E.getD p (0, 0, 0, 0)) j)

theorem far (s : Fin 24) (i j : Fin 8) (hxy : farXY i j = true) (hc0 : farC s i j = true) (x y : ℤ)
    (h : F (x, y, s) = pot (x, y, s) i) (hF : 4 < F (x, y, s)) :
    pot (x, y, s) j ≤ pot (x, y, s) i + (-2) := by
  by_contra hc
  have q := of_decide_eq_true hxy
  exact farkas x y s (fk1 i j) i (fk2 i j) i i j i 0 0 1 5 (fm1 i j) (fm2 i j) (fmj i j) (fm0 i j)
    ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2, of_decide_eq_true hc0⟩
    (pair_of (le_F _ _) h) (pair_of (le_F _ _) h) (not_pair2 hc) (bound_of hF h)

def scl (d : ℤ) : Fin 3 := if 2 ≤ d then 2 else if d = 1 then 1 else 0
theorem scl_le (d : ℤ) (hd : 0 ≤ d) : ((scl d).val : ℤ) ≤ d := by
  have e2 : ((2 : Fin 3).val : ℤ) = 2 := rfl; have e1 : ((1 : Fin 3).val : ℤ) = 1 := rfl; have e0 : ((0 : Fin 3).val : ℤ) = 0 := rfl
  unfold scl; split_ifs <;> omega
theorem scl_eq (d : ℤ) (hd : 0 ≤ d) (h1 : (scl d).val ≤ 1) : d = (scl d).val := by
  have e2 : (2 : Fin 3).val = 2 := rfl; have e1 : (1 : Fin 3).val = 1 := rfl; have e0 : (0 : Fin 3).val = 0 := rfl
  unfold scl at *; split_ifs at * <;> omega

def ruleT : ℕ := 170047711646757433110301872099223920503293733875477937829466490376358978295776399423881746460623597633516712705673870650882281137726252004481145607723088019366627877293699176703174960421642436342953811852095247980442411300412372390148401889425249379608953183059283896063656290333556093647868138785744511494829869210300616427125293830074854714586606743222780276215682833620465033607590097565603503684088354353207728038637915810052318270934002261579577215134733298220573796466134051952259879727435874827916159649649994300796746966570980002642370956741103759100492395043941071765379177537667850883184296293213076364959489221505154737415080607292663024050322138585956861726016950538818796633752613012418172485424974572368630840637058328703044356288838916754085730726491031731268025579599835644528804723036005691760700624106420069978773087870268442625964954646117817014000615041714103241142082269565574870316130006833769374044753414858750548912979457582184971113753480603352262577039658832212832745203943875311800941638298392769260530134294187792406265452199659455540413489241897102419192741041687485931806634600758696475520827449249880697233359900256477394366941269079616980838745022958147260768279111808829042771452367085992567488443673885989023848343154403523817858867478029972395835353240593661239019755164812095218400153505594790297172128421223287781313337237307346300026748660040452790617992466257433592553498157816555807407392229169984924915223936675329984952837516134770215352234366685565056905402288611109829610701628932487928052469383603279758438384792008788790277618558348370945342973091834206446874775214296315042646041565284599287126685746214402064719349773788196354241188462546834318503589028119875910934575632589929492224037955647833108214959260107861154228191183292128548911151141816338190379170518517654060112277739552169509899806715571971013481046666655622530036627416923806508941497368736087447420606320990548642436165391611041939888661387368010173071879140614143485906954408175689456937341158235622340144318599540545355074468425596213031299087703366673244919159059630532658567324995668769592432972368243343782497786127927562860737929552997073740773780080945668033470491996510391452129524769371681621675263129175940189450724128186804642462820957942107138963888838783889215388325166759587234105540558381971716633568907399356004596837040166028234949905698445615845845914210177602581464553168786540713454478262363007230081901313475065609854163827686730503736609355837891104003372505221116668422889295594572653813193776563425265466452561570136380654227304079665812712605129514894521192095714205794612486828706674860572827177437657011168779141450220041807097904451262568171435729576078868682122899958346693682197141128871891982021875212910757145658344044769119551781481103785100707907606143129818397502958279952847452938589924318741402180533936694745337493501694621694347780800805453669912716682196513812075090519272774442701633071384611575009470271182102816685494253724824016717714497768954940337635670018859200541690430544921406144714185643499535938970599011832091769709965577996083832856993398817015579837287392907814097636716224856588485849982852769103583911615367823625828212777120102798499382208973105674575503607983539691928432600633510938351354022314396067841813472921723545328572349298995666768993894861417090464942767081388563438243556625462898038681838127109794078145339453207801461848898161622586670101498212514551687993289595692142962883886155659586523952203119582247458913654500430475400974756238241441735309756115733080637182076532153190769294766208646132772945553096937263185522643861728980426037551527189693341958776
def ruleV : ℕ := 105367901362646432582781141956231830170179026709110525350123725628709788928230324319628924929321647863192227176223589363128301528254826023750893728483755318031056641125574796292591128465405442259958138376415485903508482785579447214173954717727495176748085487920265517696689896404922580838610112850174076321542800498203442417291983120853194193618544961665396297430552094729957818827019781351701937965269449653298000480873341393594809850738030998862777659517294497271276915291540180361701829449534742662815709718762102508156062578825237956644017380322059873075205462483349891903640052245213352887547395848615653161309823005410719713458443717150494178260513952377891648876706127316878349663021130875237997180221586198989926054828243473198778640682350916214197016186952850506532530761241944967481415971036414257906234221534717875374171233774806872175337047110896491232746822413554185043073194169654998368827468223832474512065844440339919779760334301252175057872263374486175163047074816479021860585956103772944904441866041388649791817312798363609783086681819352609891805227340891155302802951648257641718495723325755950353195712665934270557572974902819474491450442146622669633535365534604245966675908804818658054116981185114716788744139923287953009780010096866449319880754650843719647722950879181482079795485653843163440392998796157457700664961601666256226505458684683225716961804306926357434963580506687726705689803298018133181447947716044108016332835718876192680879655564821201494975863380665155096483192064297163130663662921923942772235220046971672584723680281358213870291205279693955885967605760
def ruleW (s k : ℕ) : ℕ := ruleV >>> (42 * (ruleT >>> (7 * (s * 72 + k)) % 2 ^ 7)) % 2 ^ 42

def rd (s : Fin 24) (i : Fin 8) (c1 c2 : Fin 3) (f : ℕ) : ℤ :=
  tget (ruleW s.val (((i.val * 3 + c1.val) * 3 + c2.val))) 7 0 f
def rk (s : Fin 24) (i : Fin 8) (c1 c2 : Fin 3) : ℕ := (rd s i c1 c2 0).toNat
def re (s : Fin 24) (i : Fin 8) (c1 c2 : Fin 3) : ℕ := (rd s i c1 c2 1).toNat
def r1 (s : Fin 24) (i : Fin 8) (c1 c2 : Fin 3) : ℤ := rd s i c1 c2 2
def r2 (s : Fin 24) (i : Fin 8) (c1 c2 : Fin 3) : ℤ := rd s i c1 c2 3
def r0 (s : Fin 24) (i : Fin 8) (c1 c2 : Fin 3) : ℤ := rd s i c1 c2 4
def rg (s : Fin 24) (i : Fin 8) (c1 c2 : Fin 3) : ℤ := rd s i c1 c2 5

def ruleOK (s : Fin 24) (i : Fin 8) (c1 c2 : Fin 3) : Bool :=
  if rk s i c1 c2 = 0 then
    decide (re s i c1 c2 < 120 ∧ srcv (re s i c1 c2) = s.val ∧ dlv (re s i c1 c2) i ≤ -1 ∧
      dlv (re s i c1 c2) (nxt i) ≤ (c1.val : ℤ) - 1 ∧ dlv (re s i c1 c2) (prv i) ≤ (c2.val : ℤ) - 1)
  else if rk s i c1 c2 = 1 then
    decide (c1.val ≤ 1 ∧ c2.val ≤ 1 ∧ 0 < r0 s i c1 c2 ∧
      r1 s i c1 c2 * (Ac i - Ac (nxt i)) + r2 s i c1 c2 * (Ac i - Ac (prv i)) = r0 s i c1 c2 * Ac i ∧
      r1 s i c1 c2 * (Bc i - Bc (nxt i)) + r2 s i c1 c2 * (Bc i - Bc (prv i)) = r0 s i c1 c2 * Bc i ∧
      r1 s i c1 c2 * ((c1.val : ℤ) - (Cc s i - Cc s (nxt i))) +
        r2 s i c1 c2 * ((c2.val : ℤ) - (Cc s i - Cc s (prv i))) + r0 s i c1 c2 * Cc s i ≤ r0 s i c1 c2 * 4)
  else if rk s i c1 c2 = 2 then
    decide (c1.val ≤ 1 ∧ rg s i c1 c2 ∣ Ac i - Ac (nxt i) ∧ rg s i c1 c2 ∣ Bc i - Bc (nxt i) ∧
      ¬ rg s i c1 c2 ∣ (c1.val : ℤ) - (Cc s i - Cc s (nxt i)))
  else if rk s i c1 c2 = 3 then
    decide (c2.val ≤ 1 ∧ rg s i c1 c2 ∣ Ac i - Ac (prv i) ∧ rg s i c1 c2 ∣ Bc i - Bc (prv i) ∧
      ¬ rg s i c1 c2 ∣ (c2.val : ℤ) - (Cc s i - Cc s (prv i)))
  else false

theorem tables_ok : (∀ i j, nonadj i j → farXY i j = true) ∧ (∀ s i j, nonadj i j → farC s i j = true) ∧
    dlOK = true ∧ (∀ s i c1 c2, ruleOK s i c1 c2 = true) := by decide +kernel

theorem edge_at (p : ℕ) (hp : p < 120) :
    srcv p = (E.getD p (0, 0, 0, 0)).1.val ∧ ∀ j, dlv p j = dl (E.getD p (0, 0, 0, 0)) j := by
  have h := tables_ok.2.2.1; unfold dlOK at h
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, List.mem_finRange, forall_const] at h
  exact h p hp

theorem point_contra (x y : ℤ) (s : Fin 24) (i : Fin 8) (c1 c2 : ℤ) (u1 u2 u0 : ℤ) (hu0 : 0 < u0)
    (ha : u1 * (Ac i - Ac (nxt i)) + u2 * (Ac i - Ac (prv i)) = u0 * Ac i)
    (hb : u1 * (Bc i - Bc (nxt i)) + u2 * (Bc i - Bc (prv i)) = u0 * Bc i)
    (hc : u1 * (c1 - (Cc s i - Cc s (nxt i))) + u2 * (c2 - (Cc s i - Cc s (prv i))) + u0 * Cc s i ≤ u0 * 4)
    (e1 : pot (x, y, s) i - pot (x, y, s) (nxt i) = c1) (e2 : pot (x, y, s) i - pot (x, y, s) (prv i) = c2)
    (hF : 4 < pot (x, y, s) i) : False := by
  have m1 : u1 * (pot (x, y, s) i - pot (x, y, s) (nxt i)) = u1 * c1 := by rw [e1]
  have m2 : u2 * (pot (x, y, s) i - pot (x, y, s) (prv i)) = u2 * c2 := by rw [e2]
  have key := mul_lt_mul_of_pos_left hF hu0
  have ha' : (u1 * (Ac i - Ac (nxt i)) + u2 * (Ac i - Ac (prv i))) * x = u0 * Ac i * x := by rw [ha]
  have hb' : (u1 * (Bc i - Bc (nxt i)) + u2 * (Bc i - Bc (prv i))) * y = u0 * Bc i * y := by rw [hb]
  simp only [pot] at m1 m2 key
  nlinarith [ha', hb', m1, m2, key, hc]

theorem dvd_contra (x y : ℤ) (a b c g : ℤ) (ha : g ∣ a) (hb : g ∣ b) (hc : ¬ g ∣ c) (e : a * x + b * y = c) : False :=
  hc (e ▸ dvd_add (dvd_mul_of_dvd_left ha x) (dvd_mul_of_dvd_left hb y))

theorem far_step (s : Fin 24) (i : Fin 8) (x y : ℤ) (h : F (x, y, s) = pot (x, y, s) i)
    (hF : 4 < F (x, y, s)) : ∃ w, G.Adj (x, y, s) w ∧ F w + 1 = F (x, y, s) := by
  have p1 : 0 ≤ pot (x, y, s) i - pot (x, y, s) (nxt i) := by have := le_F (x, y, s) (nxt i); omega
  have p2 : 0 ≤ pot (x, y, s) i - pot (x, y, s) (prv i) := by have := le_F (x, y, s) (prv i); omega
  have hv := tables_ok.2.2.2 s i (scl (pot (x, y, s) i - pot (x, y, s) (nxt i))) (scl (pot (x, y, s) i - pot (x, y, s) (prv i)))
  have q1 := scl_le _ p1; have q2 := scl_le _ p2
  unfold ruleOK at hv
  split_ifs at hv with k0 k1 k2 k3
  · simp only [decide_eq_true_eq] at hv
    obtain ⟨hlen, hsrc, hdi, hdn, hdp⟩ := hv
    obtain ⟨hs0, hdl⟩ := edge_at _ hlen
    have hmem : E.getD (re s i (scl (pot (x, y, s) i - pot (x, y, s) (nxt i))) (scl (pot (x, y, s) i - pot (x, y, s) (prv i)))) (0, 0, 0, 0) ∈ E := by
      rw [List.getD_eq_getElem _ _ hlen]; exact List.getElem_mem hlen
    rw [hdl] at hdi hdn hdp; rw [hs0] at hsrc
    generalize E.getD (re s i (scl (pot (x, y, s) i - pot (x, y, s) (nxt i))) (scl (pot (x, y, s) i - pot (x, y, s) (prv i)))) (0, 0, 0, 0) = e at hmem hsrc hdi hdn hdp
    have hs : e.1 = s := Fin.ext hsrc
    have ha := adj_of_mem e hmem x y; rw [hs] at ha
    refine ⟨_, ha, step_down _ _ ha (fun j => ?_)⟩
    have hsh := shift x y e j; rw [hs] at hsh; rw [hsh]
    have hst := (E_step e hmem j).1; have hj := le_F (x, y, s) j
    by_cases hji : j = i
    · subst hji; omega
    by_cases hjn : j = nxt i
    · subst hjn; omega
    by_cases hjp : j = prv i
    · subst hjp; omega
    have hna : nonadj i j := ⟨hji, hjn, hjp⟩
    have := far s i j (tables_ok.1 i j hna) (tables_ok.2.1 s i j hna) x y h hF
    omega
  · simp only [decide_eq_true_eq] at hv
    obtain ⟨hc1, hc2, hu0, ha, hb, hc⟩ := hv
    exact (point_contra x y s i _ _ _ _ _ hu0 ha hb hc (scl_eq _ p1 hc1) (scl_eq _ p2 hc2) (h ▸ hF)).elim
  · simp only [decide_eq_true_eq] at hv
    obtain ⟨hc1, ha, hb, hc⟩ := hv
    have e1 := scl_eq _ p1 hc1
    generalize scl (pot (x, y, s) i - pot (x, y, s) (nxt i)) = c at e1 ha hb hc
    simp only [pot] at e1
    exact (dvd_contra x y _ _ _ _ ha hb hc (by linear_combination e1)).elim
  · simp only [decide_eq_true_eq] at hv
    obtain ⟨hc2, ha, hb, hc⟩ := hv
    have e2 := scl_eq _ p2 hc2
    generalize scl (pot (x, y, s) i - pot (x, y, s) (prv i)) = c at e2 ha hb hc
    simp only [pot] at e2
    exact (dvd_contra x y _ _ _ _ ha hb hc (by linear_combination e2)).elim

theorem far_desc (v : V) (hF : 4 < F v) : ∃ w, G.Adj v w ∧ F w + 1 = F v := by
  obtain ⟨x, y, s⟩ := v; obtain ⟨i, hi⟩ := exists_F (x, y, s); exact far_step s i x y hi hF

theorem Cbound : ∀ s : Fin 24, ∀ j : Fin 8, -12 ≤ Cc s j ∧ Cc s j ≤ 12 := by decide +kernel

theorem box_pairs : 1 * Ac 1 + 2 * Ac 4 = 3 ∧ 1 * Bc 1 + 2 * Bc 4 = 0 ∧
    2 * Ac 0 + 1 * Ac 5 = (-3) ∧ 2 * Bc 0 + 1 * Bc 5 = 0 ∧
    1 * Ac 0 + 2 * Ac 5 = 0 ∧ 1 * Bc 0 + 2 * Bc 5 = 18 ∧
    1 * Ac 0 + 2 * Ac 2 = 0 ∧ 1 * Bc 0 + 2 * Bc 2 = (-30) := by
  decide +kernel

theorem coord_le (x y : ℤ) (s : Fin 24) :
    3 * x ≤ 3 * F (x, y, s) + 36 ∧
    3 * (-x) ≤ 3 * F (x, y, s) + 36 ∧
    18 * y ≤ 3 * F (x, y, s) + 36 ∧
    30 * (-y) ≤ 3 * F (x, y, s) + 36 := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := box_pairs
  have e0 : 1 * pot (x, y, s) 1 + 2 * pot (x, y, s) 4 = 3 * x + 1 * Cc s 1 + 2 * Cc s 4 := by simp only [pot]; linear_combination x * p1 + y * p2
  have q0 := le_F (x, y, s) 1; have r0 := le_F (x, y, s) 4; have k0 := Cbound s 1; have l0 := Cbound s 4
  have e1 : 2 * pot (x, y, s) 0 + 1 * pot (x, y, s) 5 = 3 * (-x) + 2 * Cc s 0 + 1 * Cc s 5 := by simp only [pot]; linear_combination x * p3 + y * p4
  have q1 := le_F (x, y, s) 0; have r1 := le_F (x, y, s) 5; have k1 := Cbound s 0; have l1 := Cbound s 5
  have e2 : 1 * pot (x, y, s) 0 + 2 * pot (x, y, s) 5 = 18 * y + 1 * Cc s 0 + 2 * Cc s 5 := by simp only [pot]; linear_combination x * p5 + y * p6
  have q2 := le_F (x, y, s) 0; have r2 := le_F (x, y, s) 5; have k2 := Cbound s 0; have l2 := Cbound s 5
  have e3 : 1 * pot (x, y, s) 0 + 2 * pot (x, y, s) 2 = 30 * (-y) + 1 * Cc s 0 + 2 * Cc s 2 := by simp only [pot]; linear_combination x * p7 + y * p8
  have q3 := le_F (x, y, s) 0; have r3 := le_F (x, y, s) 2; have k3 := Cbound s 0; have l3 := Cbound s 2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem farkas_ub (x y : ℤ) (s : Fin 24) (a1 a2 a3 : Fin 8) (t l1 l2 l3 : ℤ)
    (hc : 0 ≤ l1 ∧ 0 ≤ l2 ∧ 0 ≤ l3 ∧
      l1 * Ac a1 + l2 * Ac a2 + l3 * Ac a3 = 0 ∧
      l1 * Bc a1 + l2 * Bc a2 + l3 * Bc a3 = 0 ∧
      0 < l1 * (Cc s a1 - t) + l2 * (Cc s a2 - t) + l3 * (Cc s a3 - t))
    (h1 : pot (x, y, s) a1 ≤ t) (h2 : pot (x, y, s) a2 ≤ t) (h3 : pot (x, y, s) a3 ≤ t) : False := by
  obtain ⟨hl1, hl2, hl3, hx, hy, hk⟩ := hc
  have e1 := mul_le_mul_of_nonneg_left h1 hl1
  have e2 := mul_le_mul_of_nonneg_left h2 hl2
  have e3 := mul_le_mul_of_nonneg_left h3 hl3
  have hx' : (l1 * Ac a1 + l2 * Ac a2 + l3 * Ac a3) * x = 0 := by rw [hx, zero_mul]
  have hy' : (l1 * Bc a1 + l2 * Bc a2 + l3 * Bc a3) * y = 0 := by rw [hy, zero_mul]
  simp only [pot] at e1 e2 e3
  nlinarith [e1, e2, e3, hx', hy', hk]

theorem F_nonneg0 (x y : ℤ) : 0 ≤ F (x, y, 0) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 0) k).trans (show F (x, y, 0) ≤ -1 by omega)
  exact farkas_ub x y 0 0 4 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg1 (x y : ℤ) : 0 ≤ F (x, y, 1) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 1) k).trans (show F (x, y, 1) ≤ -1 by omega)
  exact farkas_ub x y 1 0 4 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg2 (x y : ℤ) : 0 ≤ F (x, y, 2) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 2) k).trans (show F (x, y, 2) ≤ -1 by omega)
  exact farkas_ub x y 2 0 4 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg3 (x y : ℤ) : 0 ≤ F (x, y, 3) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 3) k).trans (show F (x, y, 3) ≤ -1 by omega)
  exact farkas_ub x y 3 0 4 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg4 (x y : ℤ) : 0 ≤ F (x, y, 4) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 4) k).trans (show F (x, y, 4) ≤ -1 by omega)
  exact farkas_ub x y 4 0 4 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg5 (x y : ℤ) : 0 ≤ F (x, y, 5) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 5) k).trans (show F (x, y, 5) ≤ -1 by omega)
  exact farkas_ub x y 5 0 4 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg6 (x y : ℤ) : 0 ≤ F (x, y, 6) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 6) k).trans (show F (x, y, 6) ≤ -1 by omega)
  exact farkas_ub x y 6 0 4 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg7 (x y : ℤ) : 0 ≤ F (x, y, 7) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 7) k).trans (show F (x, y, 7) ≤ -1 by omega)
  exact farkas_ub x y 7 0 4 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg8 (x y : ℤ) : 0 ≤ F (x, y, 8) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 8) k).trans (show F (x, y, 8) ≤ -1 by omega)
  exact farkas_ub x y 8 0 4 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg9 (x y : ℤ) : 0 ≤ F (x, y, 9) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 9) k).trans (show F (x, y, 9) ≤ -1 by omega)
  exact farkas_ub x y 9 0 4 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg10 (x y : ℤ) : 0 ≤ F (x, y, 10) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 10) k).trans (show F (x, y, 10) ≤ -1 by omega)
  exact farkas_ub x y 10 0 4 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg11 (x y : ℤ) : 0 ≤ F (x, y, 11) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 11) k).trans (show F (x, y, 11) ≤ -1 by omega)
  exact farkas_ub x y 11 0 4 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg12 (x y : ℤ) : 0 ≤ F (x, y, 12) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 12) k).trans (show F (x, y, 12) ≤ -1 by omega)
  exact farkas_ub x y 12 0 4 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg13 (x y : ℤ) : 0 ≤ F (x, y, 13) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 13) k).trans (show F (x, y, 13) ≤ -1 by omega)
  exact farkas_ub x y 13 0 4 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg14 (x y : ℤ) : 0 ≤ F (x, y, 14) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 14) k).trans (show F (x, y, 14) ≤ -1 by omega)
  exact farkas_ub x y 14 0 4 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg15 (x y : ℤ) : 0 ≤ F (x, y, 15) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 15) k).trans (show F (x, y, 15) ≤ -1 by omega)
  exact farkas_ub x y 15 0 4 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg16 (x y : ℤ) : 0 ≤ F (x, y, 16) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 16) k).trans (show F (x, y, 16) ≤ -1 by omega)
  exact farkas_ub x y 16 0 4 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg17 (x y : ℤ) : 0 ≤ F (x, y, 17) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 17) k).trans (show F (x, y, 17) ≤ -1 by omega)
  exact farkas_ub x y 17 0 4 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg18 (x y : ℤ) : 0 ≤ F (x, y, 18) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 18) k).trans (show F (x, y, 18) ≤ -1 by omega)
  exact farkas_ub x y 18 0 4 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg19 (x y : ℤ) : 0 ≤ F (x, y, 19) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 19) k).trans (show F (x, y, 19) ≤ -1 by omega)
  exact farkas_ub x y 19 0 4 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg20 (x y : ℤ) : 0 ≤ F (x, y, 20) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 20) k).trans (show F (x, y, 20) ≤ -1 by omega)
  exact farkas_ub x y 20 0 4 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg21 (x y : ℤ) : 0 ≤ F (x, y, 21) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 21) k).trans (show F (x, y, 21) ≤ -1 by omega)
  exact farkas_ub x y 21 0 4 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg22 (x y : ℤ) : 0 ≤ F (x, y, 22) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 22) k).trans (show F (x, y, 22) ≤ -1 by omega)
  exact farkas_ub x y 22 0 4 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg23 (x y : ℤ) : 0 ≤ F (x, y, 23) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 23) k).trans (show F (x, y, 23) ≤ -1 by omega)
  exact farkas_ub x y 23 0 4 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)

theorem F_nonneg (v : V) : 0 ≤ F v :=
  cls (fun s => 0 ≤ F (v.1, v.2.1, s)) (F_nonneg0 v.1 v.2.1) (F_nonneg1 v.1 v.2.1) (F_nonneg2 v.1 v.2.1) (F_nonneg3 v.1 v.2.1) (F_nonneg4 v.1 v.2.1) (F_nonneg5 v.1 v.2.1) (F_nonneg6 v.1 v.2.1) (F_nonneg7 v.1 v.2.1) (F_nonneg8 v.1 v.2.1) (F_nonneg9 v.1 v.2.1) (F_nonneg10 v.1 v.2.1) (F_nonneg11 v.1 v.2.1) (F_nonneg12 v.1 v.2.1) (F_nonneg13 v.1 v.2.1) (F_nonneg14 v.1 v.2.1) (F_nonneg15 v.1 v.2.1) (F_nonneg16 v.1 v.2.1) (F_nonneg17 v.1 v.2.1) (F_nonneg18 v.1 v.2.1) (F_nonneg19 v.1 v.2.1) (F_nonneg20 v.1 v.2.1) (F_nonneg21 v.1 v.2.1) (F_nonneg22 v.1 v.2.1) (F_nonneg23 v.1 v.2.1) v.2.2

theorem near_box (x y : ℤ) (s : Fin 24) (hF : F (x, y, s) ≤ 4) :
    (-16) ≤ x ∧ x ≤ 16 ∧ (-1) ≤ y ∧ y ≤ 2 := by
  obtain ⟨b1, b2, b3, b4⟩ := coord_le x y s; omega

def hint (a b s : ℕ) : ℕ := 67899538592281542470809136588330984629470018626964956588375540579953339050559383128124861580827058244225023261224728490761569249248654509350683308358721546648438544666487787884421955442890979167802680586791195576515240978484693154874064004272335220649145722515075491903771811847430498803185831475025684188683459385450889875186917548764517736218186532900580066842843858247231567659995309933854578446284508036977255820977059628092350749222537654872788154104593357922585244407049328188863564402616490918328856330604662121257699335251084265458954838857246743753235468544986901976590988556854437059764885222910348268859558731517254079052545568006356977745086151604523697925649183697679415711960814184445504878095329691020025219498885905116541894446494219971948851732781998335349123416399974858868565070095875664792430329320327573859744912693743214230872750556013201275089739468175777627225911731299475336820842076903747701217702538014797154905156176719619096439550460323060089068036984328226331856393433174552983757346344731860816905841783149710186399764631548393524927947942790822208486301910213879282815133491288256591774825062500121486102673817683768487343891235544783113374923143710210340420308983615759586918444881081706468466406190322520233729178811427774529469752369162603769119367329997128998668133347873085092556303054642574503460840411315210926160193978230165247772387050078072314543508734294464982761038524094136700510904707213527558383289159337119832021345388612930365456890259778868616345677601987157391200909066591204819205193085447354166290003021227112661378520920443033520239527503503832842961703819831872881859216951174934256028297595047265166687316930170971520250773689600744335981493129414967380872516099410760401555142579776353700701477034312161472564922332082910437102808370696081609537755080979838900197784948184370856470933128178285788463785535313464871939686955497466059119447267321025553295753882415226558499348405179349871870430750160041304554523170123159721499432856299244908348168471623632722664737985063908772966699815097752404281409023877235732927040049572933386173934341902114633055616829548733570436944471599321329296789297405835823744851394854049128722424963453893979872818853448869547189003033782659995646634245283414433869642652422640908345878174713871032331394875386265675174475656945099903551472857397208727323374252197567077023473063215235131284666181314780392549924848886964174511239537842302632029085021671781229336917488538876808526416614674620265210535780790182073190079390084840960408535409536906304063093708642932691849016201432452064875737822588393232285120972421389961854292610769528146103791848606034005297159271896059864969106366581413092213873418599012609288146533283972875193018162958038727574687955600548883753644041380828967182488679241857842490491457947060373991622949625437456142425566620714467670499835794154509979166407172231307197135631757397161157535236131846454160419289886120161088910865109258244075313647677620815969109168985624013942671143572338935247494424762978841912428124012397294962714817899091616991380766988192181529229822615283795948811766400721761257239312863857929498647451953405059037848503648667467812179376376417510828673802785245671414067136811918705724166547761360454419132303126023251787136998350880071766409225854465544283645960509878702999341498272433947959984388216394384001772646471009405807781071533965786200080208603167719636341285434600418412943847180480786655747554312848090558989404529461642417128013611772131722781903172153408911121507904843453015473678383075679940288677510318487969409459794654505327012697920928989909457622259716874388675760529153380247757533419035404197873744073425293341373266776331124736 >>> (7 * ((a * 4 + b) * 24 + s)) % 2 ^ 7

def nearOK : Bool :=
  (List.range 33).all fun a => (List.range 4).all fun b => (List.finRange 24).all fun s =>
    decide (4 < F ((a : ℤ) + (-16), (b : ℤ) + (-1), s)) ||
      decide (((a : ℤ) + (-16), (b : ℤ) + (-1), s) = v0) ||
      decide (hint a b s.val < 120 ∧ (E.getD (hint a b s.val) (0, 0, 0, 0)).1 = s ∧
        F ((a : ℤ) + (-16) + (E.getD (hint a b s.val) (0, 0, 0, 0)).2.2.1,
          (b : ℤ) + (-1) + (E.getD (hint a b s.val) (0, 0, 0, 0)).2.2.2,
          (E.getD (hint a b s.val) (0, 0, 0, 0)).2.1) + 1 = F ((a : ℤ) + (-16), (b : ℤ) + (-1), s))

theorem nearOK_eq : nearOK = true := by decide +kernel

theorem near_desc (v : V) (hF : F v ≤ 4) (hv : v ≠ v0) : ∃ w, G.Adj v w ∧ F w + 1 = F v := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨hx1, hx2, hy1, hy2⟩ := near_box x y s hF
  have h := nearOK_eq; unfold nearOK at h
  simp only [List.all_eq_true, List.mem_range, List.mem_finRange, forall_const] at h
  have h' := h (x - (-16)).toNat (by omega) (y - (-1)).toNat (by omega) s
  have ex : (((x - (-16)).toNat : ℕ) : ℤ) + (-16) = x := by omega
  have ey : (((y - (-1)).toNat : ℕ) : ℤ) + (-1) = y := by omega
  rw [ex, ey] at h'
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h'
  rcases h' with (h1 | h1) | ⟨hlen, hs, hfe⟩
  · omega
  · exact absurd h1 hv
  · have he : E.getD (hint (x - (-16)).toNat (y - (-1)).toNat s.val) (0, 0, 0, 0) ∈ E := by
      rw [List.getD_eq_getElem _ _ hlen]; exact List.getElem_mem hlen
    generalize E.getD (hint (x - (-16)).toNat (y - (-1)).toNat s.val) (0, 0, 0, 0) = e at he hs hfe
    subst hs; exact ⟨_, adj_of_mem e he x y, hfe⟩

theorem desc (v : V) (hv : v ≠ v0) : ∃ w, G.Adj v w ∧ F w + 1 = F v := by
  by_cases hF : F v ≤ 4
  · exact near_desc v hF hv
  · exact far_desc v (by omega)

theorem dist_eq_of_potential {W : Type*} (H : SimpleGraph W) (w0 : W) (f : W → ℕ)
    (h0 : f w0 = 0) (hlip : ∀ u w, H.Adj u w → f w ≤ f u + 1)
    (hdesc : ∀ v, v ≠ w0 → ∃ w, H.Adj v w ∧ f w + 1 = f v) (v : W) :
    H.dist w0 v = f v := by
  have up : ∀ n, ∀ v, f v = n → ∃ p : H.Walk w0 v, p.length = n := by
    intro n; induction n with
    | zero =>
      intro v hv; by_cases hv0 : v = w0
      · subst hv0; exact ⟨SimpleGraph.Walk.nil, rfl⟩
      · obtain ⟨w, -, hw⟩ := hdesc v hv0; omega
    | succ n ih =>
      intro v hv
      have hv0 : v ≠ w0 := by rintro rfl; omega
      obtain ⟨w, hvw, hw⟩ := hdesc v hv0
      obtain ⟨p, hp⟩ := ih w (by omega)
      exact ⟨p.concat hvw.symm, by rw [SimpleGraph.Walk.length_concat, hp]⟩
  have low : ∀ (u : W) (p : H.Walk u v), f v ≤ f u + p.length := by
    intro u p; induction p with
    | nil => simp
    | cons h p ih => rw [SimpleGraph.Walk.length_cons]; have := hlip _ _ h; omega
  obtain ⟨p, hp⟩ := up (f v) v rfl
  apply le_antisymm
  · exact (H.dist_le p).trans hp.le
  · obtain ⟨q, hq⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist (G := H) ⟨p⟩
    have := low w0 q; omega

theorem dist_eq (v : V) : G.dist v0 v = (F v).toNat := by
  apply dist_eq_of_potential G v0 (fun v => (F v).toNat)
  · show (F v0).toNat = 0; decide
  · intro u w h; have := lip u w h; have := F_nonneg w; have := F_nonneg u; show (F w).toNat ≤ (F u).toNat + 1; omega
  · intro v hv; obtain ⟨w, hw, he⟩ := desc v hv; refine ⟨w, hw, ?_⟩; have := F_nonneg w; show (F w).toNat + 1 = (F v).toNat; omega

namespace Count

def ctab (T B off k : ℕ) : ℤ := ((T >>> (B * k) % 2 ^ B : ℕ) : ℤ) - (off : ℤ)

def gcN (k : ℕ) : ℤ := ctab 38550 2 0 k
def gc (i : Fin 8) : ℤ := gcN i.val
def ApN (k : ℕ) : ℤ := ctab 2720 2 1 k
def Ap (i : Fin 8) : ℤ := ApN i.val
def BpN (k : ℕ) : ℤ := ctab 541987209225 5 12 k
def Bp (i : Fin 8) : ℤ := BpN i.val
def alN (k : ℕ) : ℤ := ctab 2720 2 1 k
def al (i : Fin 8) : ℤ := alN i.val
def beN (k : ℕ) : ℤ := ctab 0 1 0 k
def be (i : Fin 8) : ℤ := beN i.val

theorem prim : ∀ i : Fin 8, Ac i = gc i * Ap i ∧ Bc i = gc i * Bp i ∧ 0 < gc i ∧
    al i * Ap i + be i * Bp i = 1 := by decide +kernel

def Dm (i j : Fin 8) : ℤ := Ac j * Bp i - Bc j * Ap i
def ka (i j : Fin 8) : ℤ := Ac j * al i + Bc j * be i
theorem orient : ∀ i : Fin 8, 0 < Dm i (i - 1) ∧ Dm i (i + 1) < 0 := by decide +kernel

def par (s : Fin 24) (i : Fin 8) (c u : ℤ) : V := (al i * c + Bp i * u, be i * c - Ap i * u, s)
theorem pot_par (s : Fin 24) (i j : Fin 8) (c u : ℤ) : pot (par s i c u) j = ka i j * c + Dm i j * u + Cc s j := by
  simp only [pot, par, ka, Dm]; ring
theorem par_inv (v : V) (i : Fin 8) : v = par v.2.2 i (Ap i * v.1 + Bp i * v.2.1) (be i * v.1 - al i * v.2.1) := by
  obtain ⟨x, y, s⟩ := v; have hb := (prim i).2.2.2; simp only [par, Prod.mk.injEq, and_true]
  constructor
  · linear_combination (-x) * hb
  · linear_combination (-y) * hb
theorem pot_lev (v : V) (i : Fin 8) : pot v i = gc i * (Ap i * v.1 + Bp i * v.2.1) + Cc v.2.2 i := by
  obtain ⟨h1, h2, -, -⟩ := prim i; simp only [pot]; rw [h1, h2]; ring
theorem par_inj (s : Fin 24) (i : Fin 8) (c : ℤ) : Function.Injective (par s i c) := by
  intro u u' h; simp only [par, Prod.mk.injEq] at h; have hb := (prim i).2.2.2
  have h1 : Bp i * (u - u') = 0 := by linarith [h.1]
  have h2 : Ap i * (u - u') = 0 := by linarith [h.2.1]
  have h3 : (u - u') = (u - u') * (al i * Ap i + be i * Bp i) := by rw [hb, mul_one]
  have : u - u' = 0 := by rw [h3]; linear_combination (al i) * h2 + (be i) * h1
  linarith

theorem F_attained (v : V) : ∃ k : Fin 8, pot v k = F v := by
  by_contra hne
  have h : ∀ k, pot v k ≤ F v - 1 := fun k => by have h1 := le_F v k; have h2 : pot v k ≠ F v := fun e => hne ⟨k, e⟩; omega
  have := F_le v (F v - 1) (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7); omega
noncomputable def fi (v : V) : Fin 8 := Fin.find (fun k => pot v k = F v) (F_attained v)
theorem fi_spec (v : V) : pot v (fi v) = F v ∧ ∀ j, j < fi v → pot v j < F v :=
  ⟨Fin.find_spec (F_attained v), fun j hj => lt_of_le_of_ne (le_F v j) (Fin.find_min (F_attained v) hj)⟩
theorem fi_iff (v : V) (i : Fin 8) : fi v = i ↔ pot v i = F v ∧ ∀ j, j < i → pot v j < F v := by
  constructor
  · rintro rfl; exact fi_spec v
  · rintro ⟨h1, h2⟩; obtain ⟨g1, g2⟩ := fi_spec v
    rcases lt_trichotomy (fi v) i with h | h | h
    · exact absurd g1 (ne_of_lt (h2 _ h))
    · exact h
    · exact absurd h1 (ne_of_lt (g2 _ h))
theorem ite01 (c : Prop) [Decidable c] : (0 : ℤ) ≤ (if c then 1 else 0) ∧ (if c then 1 else 0 : ℤ) ≤ 1 := by split_ifs <;> norm_num
theorem piece_iff (v : V) (i : Fin 8) (n : ℤ) :
    (F v = n ∧ fi v = i) ↔ (pot v i = n ∧ ∀ j, pot v j ≤ n - (if j < i then 1 else 0)) := by
  rw [fi_iff]; constructor
  · rintro ⟨rfl, h1, h2⟩; refine ⟨h1, fun j => ?_⟩; split_ifs with hj
    · have := h2 j hj; omega
    · have := le_F v j; omega
  · rintro ⟨h1, h2⟩
    have h3 : ∀ j, pot v j ≤ n := fun j => le_trans (h2 j) (sub_le_self n (ite01 _).1)
    have hF : F v = n := le_antisymm (F_le_all v n h3) (h1 ▸ le_F v i)
    refine ⟨hF, hF ▸ h1, fun j hj => ?_⟩; have := h2 j; rw [if_pos hj] at this; omega

def cf1N (k : ℕ) : ℤ := ctab 92338895734996568962302942967382494486935298616219783944752092235881976064 4 0 k
def cf1 (i : Fin 8) (j : Fin 8) : ℤ := cf1N (j.val + 8 * i.val)
def cf2N (k : ℕ) : ℤ := ctab 32156098948048888011694754851149835796736465577139309433392388764432877568 4 0 k
def cf2 (i : Fin 8) (j : Fin 8) : ℤ := cf2N (j.val + 8 * i.val)
def cf3N (k : ℕ) : ℤ := ctab 14010960600095190111654681745706964544404856762321151232 3 0 k
def cf3 (i : Fin 8) (j : Fin 8) : ℤ := cf3N (j.val + 8 * i.val)
def cf0N (k : ℕ) : ℤ := ctab 54033607590491382940879187618464 2 0 k
def cf0 (i : Fin 8) (j : Fin 8) : ℤ := cf0N (j.val + 8 * i.val)

def certG (i j : Fin 8) : Prop :=
  let h := i - 1; let k := i + 1
  0 ≤ cf1 i j ∧ 0 ≤ cf2 i j ∧ 0 ≤ cf3 i j ∧ 0 ≤ cf0 i j ∧
    cf1 i j * (Ac h - Ac i) + cf2 i j * (Ac k - Ac i) + cf3 i j * (Ac i - Ac j) - cf0 i j * Ac i = 0 ∧
    cf1 i j * (Bc h - Bc i) + cf2 i j * (Bc k - Bc i) + cf3 i j * (Bc i - Bc j) - cf0 i j * Bc i = 0

def cTN (k : ℕ) : ℤ := ctab 4430560554884888085173311543997638301167584081329727342144228179785069217661796022672368935906320631711630302980142521556852477844180924836124288653227731806699183863481771501431029965807029801648613749271769499360194283238352192416435346416109491916543672361238016684128612399262990741900 5 12 k
def cT (s : Fin 24) (i : Fin 8) : ℤ := cTN (i.val + 8 * s.val)
theorem cT_eq : ∀ s : Fin 24, ∀ i : Fin 8, cT s i = Cc s i := by decide +kernel

def certC (s : Fin 24) (i j : Fin 8) : Prop :=
  let h := i - 1; let k := i + 1
  0 < cf1 i j * (cT s h - cT s i + (if h < i then 1 else 0)) +
    cf2 i j * (cT s k - cT s i + (if k < i then 1 else 0)) + cf3 i j * (cT s i - cT s j) +
    cf0 i j * (3 - cT s i)
instance (i j : Fin 8) : Decidable (certG i j) := by unfold certG; infer_instance
theorem certG_ok : ∀ i j : Fin 8, j ≠ i - 1 → j ≠ i → j ≠ i + 1 → certG i j := by decide +kernel

def certCN (s i j : ℕ) : Prop :=
  0 < cf1N (j + 8 * i) * (cTN ((i + 7) % 8 + 8 * s) - cTN (i + 8 * s) +
      (if (i + 7) % 8 < i then 1 else 0)) +
    cf2N (j + 8 * i) * (cTN ((i + 1) % 8 + 8 * s) - cTN (i + 8 * s) +
      (if (i + 1) % 8 < i then 1 else 0)) +
    cf3N (j + 8 * i) * (cTN (i + 8 * s) - cTN (j + 8 * s)) +
    cf0N (j + 8 * i) * (3 - cTN (i + 8 * s))
instance (s i j : ℕ) : Decidable (certCN s i j) := by unfold certCN; infer_instance
theorem certCN_ok : ∀ s, s < 24 → ∀ i, i < 8 → ∀ j, j < 8 →
    j = (i + 7) % 8 ∨ j = i ∨ j = (i + 1) % 8 ∨ certCN s i j := by decide +kernel
theorem fin_prev : ∀ i : Fin 8, (i - 1).val = (i.val + 7) % 8 := by decide +kernel
theorem fin_next : ∀ i : Fin 8, (i + 1).val = (i.val + 1) % 8 := by decide +kernel
theorem certC_ok (s : Fin 24) (i j : Fin 8) (e1 : j ≠ i - 1) (e2 : j ≠ i) (e3 : j ≠ i + 1) : certC s i j := by
  have a1 := fin_prev i; have a2 := fin_next i
  rcases certCN_ok s.val s.isLt i.val i.isLt j.val j.isLt with h | h | h | h
  · exact absurd (Fin.ext (h.trans a1.symm)) e1
  · exact absurd (Fin.ext h) e2
  · exact absurd (Fin.ext (h.trans a2.symm)) e3
  · show 0 < cf1 i j * (cT s (i - 1) - cT s i + (if i - 1 < i then 1 else 0)) +
      cf2 i j * (cT s (i + 1) - cT s i + (if i + 1 < i then 1 else 0)) +
      cf3 i j * (cT s i - cT s j) + cf0 i j * (3 - cT s i)
    simp only [cf1, cf2, cf3, cf0, cT, Fin.lt_def, a1, a2]; exact h

theorem farkas4 (v : V) (h i k j : Fin 8) (e1 e2 r l1 l2 l3 l0 : ℤ)
    (hl : 0 ≤ l1 ∧ 0 ≤ l2 ∧ 0 ≤ l3 ∧ 0 ≤ l0)
    (hx : l1 * (Ac h - Ac i) + l2 * (Ac k - Ac i) + l3 * (Ac i - Ac j) - l0 * Ac i = 0)
    (hy : l1 * (Bc h - Bc i) + l2 * (Bc k - Bc i) + l3 * (Bc i - Bc j) - l0 * Bc i = 0)
    (hc : 0 < l1 * (Cc v.2.2 h - Cc v.2.2 i + e1) + l2 * (Cc v.2.2 k - Cc v.2.2 i + e2) +
      l3 * (Cc v.2.2 i - Cc v.2.2 j) + l0 * (r - Cc v.2.2 i))
    (f1 : pot v h ≤ pot v i - e1) (f2 : pot v k ≤ pot v i - e2) (f3 : pot v i ≤ pot v j) (f0 : r ≤ pot v i) : False := by
  have g1 := mul_nonpos_of_nonneg_of_nonpos hl.1 (show pot v h - pot v i + e1 ≤ 0 by linarith)
  have g2 := mul_nonpos_of_nonneg_of_nonpos hl.2.1 (show pot v k - pot v i + e2 ≤ 0 by linarith)
  have g3 := mul_nonpos_of_nonneg_of_nonpos hl.2.2.1 (show pot v i - pot v j ≤ 0 by linarith)
  have g0 := mul_nonpos_of_nonneg_of_nonpos hl.2.2.2 (show r - pot v i ≤ 0 by linarith)
  have e : l1 * (pot v h - pot v i + e1) + l2 * (pot v k - pot v i + e2) + l3 * (pot v i - pot v j) + l0 * (r - pot v i) =
      l1 * (Cc v.2.2 h - Cc v.2.2 i + e1) + l2 * (Cc v.2.2 k - Cc v.2.2 i + e2) + l3 * (Cc v.2.2 i - Cc v.2.2 j) + l0 * (r - Cc v.2.2 i) := by
    simp only [pot]; linear_combination v.1 * hx + v.2.1 * hy
  linarith

def lev (s : Fin 24) (i : Fin 8) (n : ℤ) : ℤ := (n - Cc s i) / gc i
theorem lev_mul (s : Fin 24) (i : Fin 8) (n : ℤ) (hd : (n - Cc s i) % gc i = 0) : gc i * lev s i n = n - Cc s i :=
  Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hd)
def Rb (s : Fin 24) (i j : Fin 8) (n : ℤ) : ℤ := n - (if j < i then 1 else 0) - ka i j * lev s i n - Cc s j
def hi (s : Fin 24) (i : Fin 8) (n : ℤ) : ℤ := Rb s i (i - 1) n / Dm i (i - 1)
def lo (s : Fin 24) (i : Fin 8) (n : ℤ) : ℤ := -(Rb s i (i + 1) n / (-Dm i (i + 1)))
theorem pot_le_iff (s : Fin 24) (i j : Fin 8) (n u : ℤ) :
    pot (par s i (lev s i n) u) j ≤ n - (if j < i then 1 else 0) ↔ Dm i j * u ≤ Rb s i j n := by
  rw [pot_par, Rb]; constructor <;> intro h <;> linarith
theorem le_hi_iff (s : Fin 24) (i : Fin 8) (n u : ℤ) : u ≤ hi s i n ↔ Dm i (i - 1) * u ≤ Rb s i (i - 1) n := by
  rw [hi, Int.le_ediv_iff_mul_le (orient i).1, mul_comm]
theorem lo_le_iff (s : Fin 24) (i : Fin 8) (n u : ℤ) : lo s i n ≤ u ↔ Dm i (i + 1) * u ≤ Rb s i (i + 1) n := by
  have hd : 0 < -Dm i (i + 1) := by linarith [(orient i).2]
  rw [lo, neg_le, Int.le_ediv_iff_mul_le hd]; constructor <;> intro h <;> linarith
theorem ka_self (i : Fin 8) : ka i i = gc i := by obtain ⟨h1, h2, -, hb⟩ := prim i; rw [ka, h1, h2]; linear_combination (gc i) * hb
theorem Dm_self (i : Fin 8) : Dm i i = 0 := by obtain ⟨h1, h2, -, -⟩ := prim i; rw [Dm, h1, h2]; ring
theorem pot_par_self (s : Fin 24) (i : Fin 8) (n u : ℤ) (hd : (n - Cc s i) % gc i = 0) : pot (par s i (lev s i n) u) i = n := by
  rw [pot_par, ka_self, Dm_self, lev_mul s i n hd]; ring

theorem par_piece (s : Fin 24) (i : Fin 8) (n u : ℤ) (hn : 3 ≤ n)
    (hd : (n - Cc s i) % gc i = 0) (h1 : lo s i n ≤ u) (h2 : u ≤ hi s i n) :
    ∀ j, pot (par s i (lev s i n) u) j ≤ n - (if j < i then 1 else 0) := by
  have hi' := pot_par_self s i n u hd
  have hh := (pot_le_iff s i (i - 1) n u).2 ((le_hi_iff s i n u).1 h2)
  have hk := (pot_le_iff s i (i + 1) n u).2 ((lo_le_iff s i n u).1 h1)
  intro j
  by_cases e1 : j = i - 1
  · rw [e1]; exact hh
  by_cases e2 : j = i
  · simp only [e2, hi', lt_irrefl, if_false, sub_zero, le_refl]
  by_cases e3 : j = i + 1
  · rw [e3]; exact hk
  obtain ⟨c1, c2, c3, c0, cx, cy⟩ := certG_ok i j e1 e2 e3
  have cc := certC_ok s i j e1 e2 e3; simp only [certC, cT_eq] at cc
  by_contra hne
  have f3 : pot (par s i (lev s i n) u) i ≤ pot (par s i (lev s i n) u) j := by
    have := (ite01 (j < i)).2; rw [hi']; linarith [not_le.1 hne]
  exact farkas4 (par s i (lev s i n) u) (i - 1) i (i + 1) j _ _ 3 _ _ _ _ ⟨c1, c2, c3, c0⟩ cx cy cc
    (by rw [hi']; exact hh) (by rw [hi']; exact hk) f3 (by rw [hi']; exact hn)

noncomputable def Bx (n : ℤ) : Finset V :=
  Finset.Icc (-(1 * n + 14)) (1 * n + 14) ×ˢ
    (Finset.Icc (-(1 * n + 14)) (1 * n + 14) ×ˢ Finset.univ)
theorem mem_Bx (v : V) (n : ℤ) (h : F v ≤ n) : v ∈ Bx n := by
  obtain ⟨x, y, s⟩ := v; obtain ⟨b1, b2, b3, b4⟩ := coord_le x y s; have h0 := F_nonneg (x, y, s)
  simp only [Bx, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true]; omega

noncomputable def PF (s : Fin 24) (i : Fin 8) (n : ℤ) : Finset V := (Bx n).filter (fun v => v.2.2 = s ∧ F v = n ∧ fi v = i)
theorem piece_eq (s : Fin 24) (i : Fin 8) (n : ℤ) (hn : 3 ≤ n) :
    PF s i n = if (n - Cc s i) % gc i = 0 then (Finset.Icc (lo s i n) (hi s i n)).image (par s i (lev s i n)) else ∅ := by
  split_ifs with hd
  · ext v; simp only [PF, Finset.mem_filter, Finset.mem_image, Finset.mem_Icc]; constructor
    · rintro ⟨-, hs, hv⟩; obtain ⟨h1, h2⟩ := (piece_iff v i n).1 hv
      have hl : lev s i n = Ap i * v.1 + Bp i * v.2.1 := by
        rw [lev, ← h1, pot_lev, hs, Int.add_sub_cancel, Int.mul_ediv_cancel_left _ (ne_of_gt (prim i).2.2.1)]
      have hv' := par_inv v i; rw [hs, ← hl] at hv'
      refine ⟨be i * v.1 - al i * v.2.1, ⟨?_, ?_⟩, hv'.symm⟩
      · rw [lo_le_iff, ← pot_le_iff, ← hv']; exact h2 (i + 1)
      · rw [le_hi_iff, ← pot_le_iff, ← hv']; exact h2 (i - 1)
    · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
      have hp := par_piece s i n u hn hd h1 h2
      have hv := (piece_iff (par s i (lev s i n) u) i n).2 ⟨pot_par_self s i n u hd, hp⟩
      exact ⟨mem_Bx _ n (le_of_eq hv.1), rfl, hv⟩
  · rw [PF]; apply Finset.filter_false_of_mem; rintro v - ⟨hs, hv⟩
    obtain ⟨h1, -⟩ := (piece_iff v i n).1 hv; apply hd
    rw [← hs, ← h1, pot_lev, Int.add_sub_cancel, Int.mul_emod_right]

def inner (s : Fin 24) (i : Fin 8) (n : ℤ) : ℤ := if (n - Cc s i) % gc i = 0 then hi s i n + 1 - lo s i n else 0
theorem card_piece (s : Fin 24) (i : Fin 8) (n : ℤ) (hn : 3 ≤ n) : (PF s i n).card = (inner s i n).toNat := by
  rw [piece_eq s i n hn, inner]; split_ifs
  · rw [Finset.card_image_of_injective _ (par_inj s i _), Int.card_Icc]
  · rfl
noncomputable def cnt (n : ℤ) : ℕ := Set.ncard {v : V | F v = n}
theorem cnt_eq_card (n : ℤ) : cnt n = ((Bx n).filter (fun v => F v = n)).card := by
  rw [cnt, ← Set.ncard_coe_finset]; congr 1; ext v
  simp only [Set.mem_ofPred_eq, Finset.coe_filter]
  exact ⟨fun h => ⟨mem_Bx v n (le_of_eq h), h⟩, fun h => h.2⟩
theorem cnt_eq_sum (n : ℤ) : cnt n = ∑ p : Fin 24 × Fin 8, (PF p.1 p.2 n).card := by
  rw [cnt_eq_card, Finset.card_eq_sum_card_fiberwise (f := fun v => (v.2.2, fi v)) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl (fun p _ => ?_); rw [PF, Finset.filter_filter]; congr 1
  apply Finset.filter_congr; intro v _; constructor
  · rintro ⟨h1, h2⟩; rw [← h2]; exact ⟨rfl, h1, rfl⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h2, by rw [h1, h3]⟩
def S (n : ℤ) : ℤ := ∑ p : Fin 24 × Fin 8, inner p.1 p.2 n

def LqN (k : ℕ) : ℤ := ctab 81677699926290 6 0 k
def Lq (i : Fin 8) : ℤ := LqN i.val
def mhN (k : ℕ) : ℤ := ctab 9709890 3 2 k
def mh (i : Fin 8) : ℤ := mhN i.val
def mkN (k : ℕ) : ℤ := ctab 4375596 3 2 k
def mk (i : Fin 8) : ℤ := mkN i.val
theorem shift_ok : ∀ i : Fin 8, (36 : ℤ) = gc i * Lq i ∧
    36 - ka i (i - 1) * Lq i = Dm i (i - 1) * mh i ∧
    36 - ka i (i + 1) * Lq i = (-Dm i (i + 1)) * mk i := by decide +kernel
theorem inner_shift (s : Fin 24) (i : Fin 8) (n : ℤ) :
    inner s i (n + 36) = inner s i n + (if (n - Cc s i) % gc i = 0 then mh i + mk i else 0) := by
  obtain ⟨e0, e1, e2⟩ := shift_ok i; have hg := (prim i).2.2.1
  have hx : n + 36 - Cc s i = (n - Cc s i) + gc i * Lq i := by linear_combination e0
  have hm : (n + 36 - Cc s i) % gc i = (n - Cc s i) % gc i := by rw [hx, Int.add_mul_emod_self_left]
  have hl : lev s i (n + 36) = lev s i n + Lq i := by rw [lev, lev, hx, Int.add_mul_ediv_left _ _ (ne_of_gt hg)]
  have r1 : Rb s i (i - 1) (n + 36) = Rb s i (i - 1) n + Dm i (i - 1) * mh i := by rw [← e1]; simp only [Rb, hl]; ring
  have r2 : Rb s i (i + 1) (n + 36) = Rb s i (i + 1) n + (-Dm i (i + 1)) * mk i := by rw [← e2]; simp only [Rb, hl]; ring
  rw [inner, inner, hm]; split_ifs
  · simp only [hi, lo, r1, r2]
    rw [Int.add_mul_ediv_left _ _ (ne_of_gt (orient i).1), Int.add_mul_ediv_left _ _ (ne_of_gt (show 0 < -Dm i (i + 1) by linarith [(orient i).2]))]
    ring
  · ring
def Gs (n : ℤ) : ℤ := ∑ q : Fin 24 × Fin 8, (if (n - Cc q.1 q.2) % gc q.2 = 0 then mh q.2 + mk q.2 else 0)
theorem S_shift (n : ℤ) : S (n + 36) = S n + Gs n := by simp only [S, Gs, inner_shift, Finset.sum_add_distrib]
theorem Gs_periodic (x q : ℤ) : Gs (x + 36 * q) = Gs x := by
  simp only [Gs]; refine Finset.sum_congr rfl (fun r _ => ?_)
  have e : x + 36 * q - Cc r.1 r.2 = (x - Cc r.1 r.2) + gc r.2 * (Lq r.2 * q) := by linear_combination q * (shift_ok r.2).1
  rw [e, Int.add_mul_emod_self_left]
theorem mhk_nonneg : ∀ i : Fin 8, 0 ≤ mh i + mk i := by decide +kernel
def gsN (c : ℕ) (n : ℤ) : ℤ := if (n - cTN c) % gcN (c % 8) = 0 then mhN (c % 8) + mkN (c % 8) else 0
theorem gsN_eq (s : Fin 24) (i : Fin 8) (n : ℤ) : gsN (i.val + 8 * s.val) n = (if (n - Cc s i) % gc i = 0 then mh i + mk i else 0) := by
  have hi := i.isLt; have h : (i.val + 8 * s.val) % 8 = i.val := by omega
  rw [gsN, h, ← cT_eq]; rfl
def GsN (n : ℤ) : ℤ := ((List.range (24 * 8)).map fun c => gsN c n).sum

def uhN (k : ℕ) : ℤ := ctab 45489 2 1 k
def uh (i : Fin 8) : ℤ := uhN i.val
def dhN (k : ℕ) : ℤ := ctab 335624331852 5 0 k
def dh (i : Fin 8) : ℤ := dhN i.val
def ukN (k : ℕ) : ℤ := ctab 20046 2 1 k
def uk (i : Fin 8) : ℤ := ukN i.val
def dkN (k : ℕ) : ℤ := ctab 432459369225 5 0 k
def dk (i : Fin 8) : ℤ := dkN i.val
def vhN (k : ℕ) : ℤ := ctab 2545033607374907771151710281222826096371639943293933507732183883737065746287531335967550481712123162430357540104962450925827091405412448556218233767907659973387994032487909552209066947319699095784884870012177009272298760723176227459960540127475413701849092979488782387870477966198411996524 5 12 k
def vh (s : Fin 24) (i : Fin 8) : ℤ := vhN (i.val + 8 * s.val)
def vkN (k : ℕ) : ℤ := ctab 5019074526298364296167039002504530586665657667968995789526245937061399936606268708850564562540865192341311566219593257910272665611368407788429801653885117505253923420460032191973973788523489595981903950403953654963789480660123769855393857834006931792919345751065318966168419299921198723468 5 12 k
def vk (s : Fin 24) (i : Fin 8) : ℤ := vkN (i.val + 8 * s.val)
def levT (s : Fin 24) (i : Fin 8) (n : ℤ) : ℤ := (n - cT s i) / gc i
def innerT (s : Fin 24) (i : Fin 8) (n : ℤ) : ℤ :=
  if (n - cT s i) % gc i = 0 then (uh i * levT s i n + vh s i) / dh i + (uk i * levT s i n + vk s i) / dk i + 1 else 0
theorem tab_ok : ∀ s : Fin 24, ∀ i : Fin 8, uh i = gc i - ka i (i - 1) ∧
    vh s i = Cc s i - Cc s (i - 1) - (if i - 1 < i then 1 else 0) ∧
    dh i = Dm i (i - 1) ∧ uk i = gc i - ka i (i + 1) ∧
    vk s i = Cc s i - Cc s (i + 1) - (if i + 1 < i then 1 else 0) ∧
    dk i = -Dm i (i + 1) := by decide +kernel
theorem inner_eq (s : Fin 24) (i : Fin 8) (n : ℤ) : inner s i n = innerT s i n := by
  have hl : levT s i n = lev s i n := by rw [levT, lev, cT_eq]
  rw [inner, innerT, cT_eq, hl]; split_ifs with hd
  · obtain ⟨e1, e2, e3, e4, e5, e6⟩ := tab_ok s i; have hc := lev_mul s i n hd
    have r1 : Rb s i (i - 1) n = uh i * lev s i n + vh s i := by rw [e1, e2, Rb]; linear_combination (-1 : ℤ) * hc
    have r2 : Rb s i (i + 1) n = uk i * lev s i n + vk s i := by rw [e4, e5, Rb]; linear_combination (-1 : ℤ) * hc
    rw [hi, lo, r1, r2, e3, e6]; ring
  · rfl
def ST (n : ℤ) : ℤ := ∑ p : Fin 24 × Fin 8, innerT p.1 p.2 n
theorem S_eq_ST (n : ℤ) : S n = ST n := by simp only [S, ST, inner_eq]
def innerN (c : ℕ) (n : ℤ) : ℤ :=
  if (n - cTN c) % gcN (c % 8) = 0 then
    (uhN (c % 8) * ((n - cTN c) / gcN (c % 8)) + vhN c) / dhN (c % 8) +
      (ukN (c % 8) * ((n - cTN c) / gcN (c % 8)) + vkN c) / dkN (c % 8) + 1
  else 0
theorem innerN_eq (s : Fin 24) (i : Fin 8) (n : ℤ) : innerN (i.val + 8 * s.val) n = innerT s i n := by
  have hi := i.isLt; have h : (i.val + 8 * s.val) % 8 = i.val := by omega
  rw [innerN, h]; rfl
theorem sum_range_list (f : ℕ → ℤ) (N : ℕ) : ∑ c ∈ Finset.range N, f c = ((List.range N).map f).sum := by
  rw [Finset.sum_eq_multiset_sum, Finset.range_val, ← Multiset.coe_range, Multiset.map_coe, Multiset.sum_coe]
def STN (n : ℤ) : ℤ := ((List.range (24 * 8)).map fun c => innerN c n).sum
theorem ST_eq_STN (n : ℤ) : ST n = STN n := by
  rw [ST, STN, Fintype.sum_equiv finProdFinEquiv (fun q : Fin 24 × Fin 8 => innerT q.1 q.2 n)
    (fun c : Fin (24 * 8) => innerN c.val n) (fun q => (innerN_eq q.1 q.2 n).symm),
    Fin.sum_univ_eq_sum_range (fun c => innerN c n) (24 * 8), sum_range_list]
theorem Gs_eq_GsN (n : ℤ) : Gs n = GsN n := by
  rw [Gs, GsN, Fintype.sum_equiv finProdFinEquiv
    (fun q : Fin 24 × Fin 8 => if (n - Cc q.1 q.2) % gc q.2 = 0 then mh q.2 + mk q.2 else 0)
    (fun c : Fin (24 * 8) => gsN c.val n) (fun q => (gsN_eq q.1 q.2 n).symm),
    Fin.sum_univ_eq_sum_range (fun c => gsN c n) (24 * 8), sum_range_list]

def dv (t : ℕ) : ℕ := [192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192, 192].getD (t % 36) 0
def b (n : ℕ) : ℕ := if n < 3 then [1, 5, 11].getD n 0 else dv (n - 3) * ((n - 3) / 36) + [15, 22, 27, 31, 38, 42, 48, 54, 58, 65, 69, 74, 81, 85, 91, 96, 101, 107, 111, 118, 123, 127, 134, 138, 144, 150, 154, 161, 165, 170, 177, 181, 187, 192, 197, 203].getD ((n - 3) % 36) 0
theorem b_step (n : ℕ) (hn : 3 ≤ n) : b (n + 36) = b n + dv (n - 3) := by
  rw [b, b, if_neg (show ¬ (n + 36 < 3) by omega), if_neg (show ¬ (n < 3) by omega),
    show n + 36 - 3 = n - 3 + 36 by omega, dv, dv, Nat.add_mod_right, Nat.add_div_right _ (by norm_num : 0 < 36)]
  ring
theorem grow_base : ∀ t : ℕ, t < 36 → (dv t : ℤ) = GsN (3 + (t : ℤ)) := by decide +kernel
theorem grow (n : ℕ) (hn : 3 ≤ n) : (dv (n - 3) : ℤ) = Gs n := by
  have h1 := grow_base ((n - 3) % 36) (Nat.mod_lt _ (by norm_num))
  have e1 : dv ((n - 3) % 36) = dv (n - 3) := by rw [dv, dv, Nat.mod_mod_of_dvd _ (by norm_num : 36 ∣ 36)]
  rw [e1, ← Gs_eq_GsN] at h1; rw [h1]
  have e : (((3 : ℤ) + (((n - 3) % 36 : ℕ) : ℤ)) + 36 * (((n - 3) / 36 : ℕ) : ℤ)) = n := by
    have := Nat.mod_add_div (n - 3) 36; omega
  rw [← e, Gs_periodic]

theorem period_ok : ∀ r : ℕ, r < 36 →
    ((List.range (24 * 8)).all fun c => decide (0 ≤ innerN c (3 + (r : ℤ)))) = true ∧
      STN (3 + (r : ℤ)) = b (3 + r) := by decide +kernel
theorem inner_nonneg (s : Fin 24) (i : Fin 8) (n : ℤ) (hn : 3 ≤ n) : 0 ≤ inner s i n := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 3 + t := ⟨(n - 3).toNat, by omega⟩
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ht : t < 36
    · rw [inner_eq, ← innerN_eq]; have hc : i.val + 8 * s.val < 24 * 8 := by have := i.isLt; have := s.isLt; omega
      exact of_decide_eq_true (List.all_eq_true.1 (period_ok t ht).1 _ (List.mem_range.2 hc))
    · have := ih (t - 36) (by omega) (by omega)
      have e : (3 : ℤ) + t = (3 + (t - 36 : ℕ)) + 36 := by push_cast [Nat.cast_sub (by omega : 36 ≤ t)]; ring
      rw [e, inner_shift]; have hpos := mhk_nonneg i; split_ifs <;> linarith
theorem cnt_eq_S (n : ℤ) (hn : 3 ≤ n) : (cnt n : ℤ) = S n := by
  rw [cnt_eq_sum, S, Nat.cast_sum]; refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [card_piece p.1 p.2 n hn]; exact Int.toNat_of_nonneg (inner_nonneg p.1 p.2 n hn)
theorem S_eq_b (n : ℕ) (hn : 3 ≤ n) : S n = b n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 39
    · obtain ⟨r, rfl⟩ : ∃ r, n = 3 + r := ⟨n - 3, by omega⟩
      rw [S_eq_ST, ST_eq_STN]; push_cast; exact (period_ok r (by omega)).2
    · have h1 := ih (n - 36) (by omega) (by omega)
      have h2 := S_shift ((n - 36 : ℕ) : ℤ)
      have h3 := b_step (n - 36) (by omega)
      have h4 := grow (n - 36) (by omega)
      rw [show n - 36 + 36 = n by omega] at h3
      rw [show ((n - 36 : ℕ) : ℤ) + 36 = n by omega] at h2
      rw [h2, h1, h3]; push_cast; linarith

theorem small_box (x y : ℤ) (s : Fin 24) (h : F (x, y, s) ≤ 2) :
    (-14) ≤ x ∧ x ≤ 14 ∧ (-1) ≤ y ∧ y ≤ 2 := by
  obtain ⟨b1, b2, b3, b4⟩ := coord_le x y s; omega
def smallL : List V := [((-1), (-1), 1), ((-1), (-1), 2), ((-1), (-1), 3), ((-1), 0, 0), ((-1), 0, 6), ((-1), 0, 7), ((-1), 0, 9), (0, (-1), 1), (0, (-1), 2), (0, (-1), 3), (0, (-1), 5), (0, 0, 0), (0, 0, 6), (0, 0, 7), (0, 0, 9), (0, 0, 11), (1, 0, 0)]
def smallOK : Bool :=
  (List.range 29).all fun a => (List.range 4).all fun b => (List.finRange 24).all fun s =>
    decide (2 < F ((a : ℤ) + (-14), (b : ℤ) + (-1), s)) ||
      decide (((a : ℤ) + (-14), (b : ℤ) + (-1), s) ∈ smallL)
theorem smallOK_eq : smallOK = true := by decide +kernel
theorem small_mem (v : V) (hF : F v ≤ 2) : v ∈ smallL := by
  obtain ⟨x, y, s⟩ := v; obtain ⟨hx1, hx2, hy1, hy2⟩ := small_box x y s hF
  have h := smallOK_eq; unfold smallOK at h
  simp only [List.all_eq_true, List.mem_range, List.mem_finRange, forall_const] at h
  have h' := h (x - (-14)).toNat (by omega) (y - (-1)).toNat (by omega) s
  have ex : (((x - (-14)).toNat : ℕ) : ℤ) + (-14) = x := by omega
  have ey : (((y - (-1)).toNat : ℕ) : ℤ) + (-1) = y := by omega
  rw [ex, ey] at h'; simp only [Bool.or_eq_true, decide_eq_true_eq] at h'
  rcases h' with h1 | h1
  · omega
  · exact h1
theorem cnt_small (n : ℤ) (hn : n ≤ 2) : cnt n = ((smallL.filter (fun v => decide (F v = n))).toFinset).card := by
  rw [cnt, ← Set.ncard_coe_finset]; congr 1; ext v
  simp only [Set.mem_ofPred_eq, List.coe_toFinset, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => ⟨small_mem v (by omega), h⟩, fun h => h.2⟩
theorem small_ok : ∀ n : ℕ, n < 3 → ((smallL.filter (fun v => decide (F v = (n : ℤ)))).toFinset).card = b n := by decide +kernel
theorem a_eq_cnt (n : ℕ) : a n = cnt n := by
  rw [a, cnt]; congr 1; ext v; simp only [Set.mem_ofPred_eq, dist_eq]; have := F_nonneg v; omega
theorem a_eq_S (n : ℕ) (hn : 3 ≤ n) : (a n : ℤ) = S n := by rw [a_eq_cnt]; exact cnt_eq_S n (by exact_mod_cast hn)
theorem a_eq_b (n : ℕ) : a n = b n := by
  rcases (show n < 3 ∨ 3 ≤ n by omega) with h | h
  · rw [a_eq_cnt, cnt_small _ (by omega)]; exact small_ok n h
  · have h1 := a_eq_S n h; rw [S_eq_b n h] at h1; exact_mod_cast h1

theorem drec_base : ∀ t : ℕ, t < 36 → (dv (t + 12) : ℤ) = 2 * (dv (t + 11) : ℤ) - 2 * (dv (t + 10) : ℤ) + 3 * (dv (t + 9) : ℤ) - 4 * (dv (t + 8) : ℤ) + 4 * (dv (t + 7) : ℤ) - 4 * (dv (t + 6) : ℤ) + 4 * (dv (t + 5) : ℤ) - 4 * (dv (t + 4) : ℤ) + 3 * (dv (t + 3) : ℤ) - 2 * (dv (t + 2) : ℤ) + 2 * (dv (t + 1) : ℤ) - (dv (t + 0) : ℤ) := by decide +kernel
theorem drec (t : ℕ) : (dv (t + 12) : ℤ) = 2 * (dv (t + 11) : ℤ) - 2 * (dv (t + 10) : ℤ) + 3 * (dv (t + 9) : ℤ) - 4 * (dv (t + 8) : ℤ) + 4 * (dv (t + 7) : ℤ) - 4 * (dv (t + 6) : ℤ) + 4 * (dv (t + 5) : ℤ) - 4 * (dv (t + 4) : ℤ) + 3 * (dv (t + 3) : ℤ) - 2 * (dv (t + 2) : ℤ) + 2 * (dv (t + 1) : ℤ) - (dv (t + 0) : ℤ) := by
  have e : ∀ o : ℕ, dv (t + o) = dv (t % 36 + o) := fun o => by rw [dv, dv, Nat.mod_add_mod]
  rw [e 0, e 1, e 2, e 3, e 4, e 5, e 6, e 7, e 8, e 9, e 10, e 11, e 12]
  exact drec_base (t % 36) (Nat.mod_lt _ (by norm_num))

theorem recur_base : ∀ q : ℕ, q < 38 → (b (q + 13) : ℤ) = 2 * (b (q + 12) : ℤ) - 2 * (b (q + 11) : ℤ) + 3 * (b (q + 10) : ℤ) - 4 * (b (q + 9) : ℤ) + 4 * (b (q + 8) : ℤ) - 4 * (b (q + 7) : ℤ) + 4 * (b (q + 6) : ℤ) - 4 * (b (q + 5) : ℤ) + 3 * (b (q + 4) : ℤ) - 2 * (b (q + 3) : ℤ) + 2 * (b (q + 2) : ℤ) - (b (q + 1) : ℤ) := by decide +kernel
theorem b_recur (q : ℕ) : (b (q + 13) : ℤ) = 2 * (b (q + 12) : ℤ) - 2 * (b (q + 11) : ℤ) + 3 * (b (q + 10) : ℤ) - 4 * (b (q + 9) : ℤ) + 4 * (b (q + 8) : ℤ) - 4 * (b (q + 7) : ℤ) + 4 * (b (q + 6) : ℤ) - 4 * (b (q + 5) : ℤ) + 3 * (b (q + 4) : ℤ) - 2 * (b (q + 3) : ℤ) + 2 * (b (q + 2) : ℤ) - (b (q + 1) : ℤ) := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rcases (show q < 38 ∨ 38 ≤ q by omega) with hq | hq
    · exact recur_base q hq
    · obtain ⟨u, rfl⟩ : ∃ u, q = u + 38 := ⟨q - 38, by omega⟩
      have h0 : (b ((u + 2) + 13) : ℤ) = 2 * (b ((u + 2) + 12) : ℤ) - 2 * (b ((u + 2) + 11) : ℤ) + 3 * (b ((u + 2) + 10) : ℤ) - 4 * (b ((u + 2) + 9) : ℤ) + 4 * (b ((u + 2) + 8) : ℤ) - 4 * (b ((u + 2) + 7) : ℤ) + 4 * (b ((u + 2) + 6) : ℤ) - 4 * (b ((u + 2) + 5) : ℤ) + 3 * (b ((u + 2) + 4) : ℤ) - 2 * (b ((u + 2) + 3) : ℤ) + 2 * (b ((u + 2) + 2) : ℤ) - (b ((u + 2) + 1) : ℤ) := ih (u + 2) (by omega)
      have st0 : b (u + 51) = b (u + 15) + dv (u + 12) := by
        have h := b_step (u + 15) (by omega)
        rw [show u + 15 + 36 = u + 51 by omega, show u + 15 - 3 = u + 12 by omega] at h
        exact h
      have st1 : b (u + 50) = b (u + 14) + dv (u + 11) := by
        have h := b_step (u + 14) (by omega)
        rw [show u + 14 + 36 = u + 50 by omega, show u + 14 - 3 = u + 11 by omega] at h
        exact h
      have st2 : b (u + 49) = b (u + 13) + dv (u + 10) := by
        have h := b_step (u + 13) (by omega)
        rw [show u + 13 + 36 = u + 49 by omega, show u + 13 - 3 = u + 10 by omega] at h
        exact h
      have st3 : b (u + 48) = b (u + 12) + dv (u + 9) := by
        have h := b_step (u + 12) (by omega)
        rw [show u + 12 + 36 = u + 48 by omega, show u + 12 - 3 = u + 9 by omega] at h
        exact h
      have st4 : b (u + 47) = b (u + 11) + dv (u + 8) := by
        have h := b_step (u + 11) (by omega)
        rw [show u + 11 + 36 = u + 47 by omega, show u + 11 - 3 = u + 8 by omega] at h
        exact h
      have st5 : b (u + 46) = b (u + 10) + dv (u + 7) := by
        have h := b_step (u + 10) (by omega)
        rw [show u + 10 + 36 = u + 46 by omega, show u + 10 - 3 = u + 7 by omega] at h
        exact h
      have st6 : b (u + 45) = b (u + 9) + dv (u + 6) := by
        have h := b_step (u + 9) (by omega)
        rw [show u + 9 + 36 = u + 45 by omega, show u + 9 - 3 = u + 6 by omega] at h
        exact h
      have st7 : b (u + 44) = b (u + 8) + dv (u + 5) := by
        have h := b_step (u + 8) (by omega)
        rw [show u + 8 + 36 = u + 44 by omega, show u + 8 - 3 = u + 5 by omega] at h
        exact h
      have st8 : b (u + 43) = b (u + 7) + dv (u + 4) := by
        have h := b_step (u + 7) (by omega)
        rw [show u + 7 + 36 = u + 43 by omega, show u + 7 - 3 = u + 4 by omega] at h
        exact h
      have st9 : b (u + 42) = b (u + 6) + dv (u + 3) := by
        have h := b_step (u + 6) (by omega)
        rw [show u + 6 + 36 = u + 42 by omega, show u + 6 - 3 = u + 3 by omega] at h
        exact h
      have st10 : b (u + 41) = b (u + 5) + dv (u + 2) := by
        have h := b_step (u + 5) (by omega)
        rw [show u + 5 + 36 = u + 41 by omega, show u + 5 - 3 = u + 2 by omega] at h
        exact h
      have st11 : b (u + 40) = b (u + 4) + dv (u + 1) := by
        have h := b_step (u + 4) (by omega)
        rw [show u + 4 + 36 = u + 40 by omega, show u + 4 - 3 = u + 1 by omega] at h
        exact h
      have st12 : b (u + 39) = b (u + 3) + dv (u + 0) := by
        have h := b_step (u + 3) (by omega)
        rw [show u + 3 + 36 = u + 39 by omega, show u + 3 - 3 = u + 0 by omega] at h
        exact h
      have hd := drec u
      rw [show (u + 2) + 13 = u + 15 by omega, show (u + 2) + 12 = u + 14 by omega, show (u + 2) + 11 = u + 13 by omega, show (u + 2) + 10 = u + 12 by omega, show (u + 2) + 9 = u + 11 by omega, show (u + 2) + 8 = u + 10 by omega, show (u + 2) + 7 = u + 9 by omega, show (u + 2) + 6 = u + 8 by omega, show (u + 2) + 5 = u + 7 by omega, show (u + 2) + 4 = u + 6 by omega, show (u + 2) + 3 = u + 5 by omega, show (u + 2) + 2 = u + 4 by omega, show (u + 2) + 1 = u + 3 by omega] at h0
      rw [show u + 38 + 13 = u + 51 by omega, show u + 38 + 12 = u + 50 by omega, show u + 38 + 11 = u + 49 by omega, show u + 38 + 10 = u + 48 by omega, show u + 38 + 9 = u + 47 by omega, show u + 38 + 8 = u + 46 by omega, show u + 38 + 7 = u + 45 by omega, show u + 38 + 6 = u + 44 by omega, show u + 38 + 5 = u + 43 by omega, show u + 38 + 4 = u + 42 by omega, show u + 38 + 3 = u + 41 by omega, show u + 38 + 2 = u + 40 by omega, show u + 38 + 1 = u + 39 by omega]
      omega

theorem recur : ∀ n : ℕ, 12 < n → (a n : ℤ) = 2 * a (n - 1) - 2 * a (n - 2) + 3 * a (n - 3) - 4 * a (n - 4) + 4 * a (n - 5) - 4 * a (n - 6) + 4 * a (n - 7) - 4 * a (n - 8) + 3 * a (n - 9) - 2 * a (n - 10) + 2 * a (n - 11) - a (n - 12) := by
  intro n hn
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 13 := ⟨n - 13, by omega⟩
  rw [show q + 13 - 1 = q + 12 by omega, show q + 13 - 2 = q + 11 by omega, show q + 13 - 3 = q + 10 by omega, show q + 13 - 4 = q + 9 by omega, show q + 13 - 5 = q + 8 by omega, show q + 13 - 6 = q + 7 by omega, show q + 13 - 7 = q + 6 by omega, show q + 13 - 8 = q + 5 by omega, show q + 13 - 9 = q + 4 by omega, show q + 13 - 10 = q + 3 by omega, show q + 13 - 11 = q + 2 by omega, show q + 13 - 12 = q + 1 by omega]
  simp only [a_eq_b]
  exact b_recur q

theorem bv0 : b 0 = 1 := by decide
theorem bv1 : b 1 = 5 := by decide
theorem bv2 : b 2 = 11 := by decide
theorem bv3 : b 3 = 15 := by decide
theorem bv4 : b 4 = 22 := by decide
theorem bv5 : b 5 = 27 := by decide
theorem bv6 : b 6 = 31 := by decide
theorem bv7 : b 7 = 38 := by decide
theorem bv8 : b 8 = 42 := by decide
theorem bv9 : b 9 = 48 := by decide
theorem bv10 : b 10 = 54 := by decide
theorem bv11 : b 11 = 58 := by decide
theorem bv12 : b 12 = 65 := by decide

open PowerSeries in
theorem gf : PowerSeries.mk (fun n => (a n : ℚ)) * ((X - 1) ^ 2 * (X ^ 2 - X + 1) * (X ^ 2 + X + 1) * (X ^ 6 - X ^ 3 + 1)) =
      X ^ 12 + 3 * X ^ 11 + 3 * X ^ 10 + 3 * X ^ 8 - 4 * X ^ 7 + 4 * X ^ 6 - 4 * X ^ 5 + 3 * X ^ 4 + 3 * X ^ 2 + 3 * X + 1 := by
  set A : ℚ⟦X⟧ := PowerSeries.mk (fun n => (a n : ℚ)) with hA
  have e1 : A * ((X - 1) ^ 2 * (X ^ 2 - X + 1) * (X ^ 2 + X + 1) * (X ^ 6 - X ^ 3 + 1)) = C 1 * A - C 2 * (A * X ^ 1) + C 2 * (A * X ^ 2) - C 3 * (A * X ^ 3) + C 4 * (A * X ^ 4) - C 4 * (A * X ^ 5) + C 4 * (A * X ^ 6) - C 4 * (A * X ^ 7) + C 4 * (A * X ^ 8) - C 3 * (A * X ^ 9) + C 2 * (A * X ^ 10) - C 2 * (A * X ^ 11) + C 1 * (A * X ^ 12) := by simp only [map_ofNat, map_one, map_neg]; ring
  have e2 : (X ^ 12 + 3 * X ^ 11 + 3 * X ^ 10 + 3 * X ^ 8 - 4 * X ^ 7 + 4 * X ^ 6 - 4 * X ^ 5 + 3 * X ^ 4 + 3 * X ^ 2 + 3 * X + 1 : ℚ⟦X⟧) = C 1 + X ^ 1 * C 3 + X ^ 2 * C 3 + X ^ 4 * C 3 - X ^ 5 * C 4 + X ^ 6 * C 4 - X ^ 7 * C 4 + X ^ 8 * C 3 + X ^ 10 * C 3 + X ^ 11 * C 3 + X ^ 12 * C 1 := by simp only [map_ofNat, map_one, map_neg]; ring
  rw [e1, e2]; ext n
  have hc : ∀ k, coeff k A = (b k : ℚ) := fun k => by rw [hA, coeff_mk, a_eq_b]
  simp only [map_add, map_sub, map_neg, coeff_C_mul, coeff_mul_C, coeff_X_pow, coeff_mul_X_pow', coeff_C, hc]
  rcases Nat.lt_or_ge n 13 with hn | hn
  · interval_cases n <;> norm_num [bv0, bv1, bv2, bv3, bv4, bv5, bv6, bv7, bv8, bv9, bv10, bv11, bv12]
  · obtain ⟨q, rfl⟩ : ∃ q, n = q + 13 := ⟨n - 13, by omega⟩
    have h : (b ((q + 0) + 13) : ℤ) = 2 * (b ((q + 0) + 12) : ℤ) - 2 * (b ((q + 0) + 11) : ℤ) + 3 * (b ((q + 0) + 10) : ℤ) - 4 * (b ((q + 0) + 9) : ℤ) + 4 * (b ((q + 0) + 8) : ℤ) - 4 * (b ((q + 0) + 7) : ℤ) + 4 * (b ((q + 0) + 6) : ℤ) - 4 * (b ((q + 0) + 5) : ℤ) + 3 * (b ((q + 0) + 4) : ℤ) - 2 * (b ((q + 0) + 3) : ℤ) + 2 * (b ((q + 0) + 2) : ℤ) - (b ((q + 0) + 1) : ℤ) := b_recur (q + 0)
    rw [show (q + 0) + 13 = q + 13 by omega, show (q + 0) + 12 = q + 12 by omega, show (q + 0) + 11 = q + 11 by omega, show (q + 0) + 10 = q + 10 by omega, show (q + 0) + 9 = q + 9 by omega, show (q + 0) + 8 = q + 8 by omega, show (q + 0) + 7 = q + 7 by omega, show (q + 0) + 6 = q + 6 by omega, show (q + 0) + 5 = q + 5 by omega, show (q + 0) + 4 = q + 4 by omega, show (q + 0) + 3 = q + 3 by omega, show (q + 0) + 2 = q + 2 by omega, show (q + 0) + 1 = q + 1 by omega] at h
    have hq := congrArg (fun z : ℤ => (z : ℚ)) h
    push_cast at hq
    simp only [show q + 13 - 1 = q + 12 by omega, show 1 ≤ q + 13 by omega, show q + 13 - 2 = q + 11 by omega, show 2 ≤ q + 13 by omega, show q + 13 - 3 = q + 10 by omega, show 3 ≤ q + 13 by omega, show q + 13 - 4 = q + 9 by omega, show 4 ≤ q + 13 by omega, show q + 13 - 5 = q + 8 by omega, show 5 ≤ q + 13 by omega, show q + 13 - 6 = q + 7 by omega, show 6 ≤ q + 13 by omega, show q + 13 - 7 = q + 6 by omega, show 7 ≤ q + 13 by omega, show q + 13 - 8 = q + 5 by omega, show 8 ≤ q + 13 by omega, show q + 13 - 9 = q + 4 by omega, show 9 ≤ q + 13 by omega, show q + 13 - 10 = q + 3 by omega, show 10 ≤ q + 13 by omega, show q + 13 - 11 = q + 2 by omega, show 11 ≤ q + 13 by omega, show q + 13 - 12 = q + 1 by omega, show 12 ≤ q + 13 by omega, show ¬ q + 13 = 0 by omega, show ¬ q + 13 = 1 by omega, show ¬ q + 13 = 2 by omega, show ¬ q + 13 = 4 by omega, show ¬ q + 13 = 5 by omega, show ¬ q + 13 = 6 by omega, show ¬ q + 13 = 7 by omega, show ¬ q + 13 = 8 by omega, show ¬ q + 13 = 10 by omega, show ¬ q + 13 = 11 by omega, show ¬ q + 13 = 12 by omega, if_true, if_false]
    linear_combination (1) * hq

end Count

open PowerSeries in
theorem conjecture :
    PowerSeries.mk (fun n => (a n : ℚ)) * ((X - 1) ^ 2 * (X ^ 2 - X + 1) * (X ^ 2 + X + 1) * (X ^ 6 - X ^ 3 + 1)) =
          X ^ 12 + 3 * X ^ 11 + 3 * X ^ 10 + 3 * X ^ 8 - 4 * X ^ 7 + 4 * X ^ 6 - 4 * X ^ 5 + 3 * X ^ 4 + 3 * X ^ 2 + 3 * X + 1 ∧
        ∀ n : ℕ, 12 < n → (a n : ℤ) = 2 * a (n - 1) - 2 * a (n - 2) + 3 * a (n - 3) - 4 * a (n - 4) + 4 * a (n - 5) - 4 * a (n - 6) + 4 * a (n - 7) - 4 * a (n - 8) + 3 * a (n - 9) - 2 * a (n - 10) + 2 * a (n - 11) - a (n - 12) :=
  ⟨Count.gf, Count.recur⟩

end OMA.S_oeis_a314070

theorem OMA.solution : type_of% @OMA.S_oeis_a314070.main :=
  OMA.S_oeis_a314070.conjecture
