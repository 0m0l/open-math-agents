import OMAStatements.S_oeis_a315942

namespace OMA.S_oeis_a315942

abbrev V := ℤ × ℤ × Fin 30

def tget (T B off k : ℕ) : ℤ := ((T >>> (B * k) % 2 ^ B : ℕ) : ℤ) - (off : ℤ)

def CcT (s : ℕ) : ℕ :=
  match s with
  | 0 => 11797422
  | 1 => 11867037
  | 2 => 6715527
  | 3 => 7759752
  | 4 => 7690137
  | 5 => 6576297
  | 6 => 10753197
  | 7 => 10822812
  | 8 => 10892427
  | 9 => 12006267
  | 10 => 6785142
  | 11 => 7829367
  | 12 => 8803977
  | 13 => 7620522
  | 14 => 11101272
  | 15 => 6924372
  | 16 => 12075882
  | 17 => 11031657
  | 18 => 9708972
  | 19 => 8664747
  | 20 => 8734362
  | 21 => 9848202
  | 22 => 10962042
  | 23 => 6854757
  | 24 => 8873592
  | 25 => 10057047
  | 26 => 9917817
  | 27 => 8943207
  | 28 => 7898982
  | 29 => 7968597
  | _ => 0

def Ac (i : Fin 6) : ℤ := tget 445536 4 6 i.val
def Bc (i : Fin 6) : ℤ := tget 7128576 4 6 i.val
def Cc (s : Fin 30) (i : Fin 6) : ℤ := tget (CcT s.val) 4 7 i.val

def pot (v : V) (i : Fin 6) : ℤ := Ac i * v.1 + Bc i * v.2.1 + Cc v.2.2 i

def F (v : V) : ℤ := max (max (max (max (max (pot v 0) (pot v 1)) (pot v 2)) (pot v 3)) (pot v 4)) (pot v 5)

theorem le_F0 (v : V) : pot v 0 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_refl _)))))
theorem le_F1 (v : V) : pot v 1 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))
theorem le_F2 (v : V) : pot v 2 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))
theorem le_F3 (v : V) : pot v 3 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
theorem le_F4 (v : V) : pot v 4 ≤ F v := le_max_of_le_left (le_max_right _ _)
theorem le_F5 (v : V) : pot v 5 ≤ F v := le_max_right _ _

theorem le_F (v : V) (i : Fin 6) : pot v i ≤ F v := by
  fin_cases i
  exacts [le_F0 v, le_F1 v, le_F2 v, le_F3 v, le_F4 v, le_F5 v]

theorem F_le (v : V) (t : ℤ) (h0 : pot v 0 ≤ t) (h1 : pot v 1 ≤ t) (h2 : pot v 2 ≤ t) (h3 : pot v 3 ≤ t) (h4 : pot v 4 ≤ t) (h5 : pot v 5 ≤ t) : F v ≤ t :=
  max_le (max_le (max_le (max_le (max_le (h0) h1) h2) h3) h4) h5

theorem F_le_all (v : V) (t : ℤ) (h : ∀ i, pot v i ≤ t) : F v ≤ t :=
  F_le v t (h 0) (h 1) (h 2) (h 3) (h 4) (h 5)

theorem max_ex {v : V} {a b : ℤ} (ha : ∃ i, a = pot v i) (hb : ∃ i, b = pot v i) :
    ∃ i, max a b = pot v i := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem exists_F (v : V) : ∃ i, F v = pot v i := max_ex (max_ex (max_ex (max_ex (max_ex (⟨0, rfl⟩) ⟨1, rfl⟩) ⟨2, rfl⟩) ⟨3, rfl⟩) ⟨4, rfl⟩) ⟨5, rfl⟩

theorem cls (P : Fin 30 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11) (h12 : P 12) (h13 : P 13) (h14 : P 14) (h15 : P 15) (h16 : P 16) (h17 : P 17) (h18 : P 18) (h19 : P 19) (h20 : P 20) (h21 : P 21) (h22 : P 22) (h23 : P 23) (h24 : P 24) (h25 : P 25) (h26 : P 26) (h27 : P 27) (h28 : P 28) (h29 : P 29) : ∀ s, P s := by
  intro s
  fin_cases s
  exacts [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29]

def dl (e : Fin 30 × Fin 30 × ℤ × ℤ) (j : Fin 6) : ℤ := Ac j * e.2.2.1 + Bc j * e.2.2.2 + Cc e.2.1 j - Cc e.1 j

theorem E_step : ∀ e ∈ E, ∀ j : Fin 6, dl e j ≤ 1 ∧ -dl e j ≤ 1 := by decide +kernel

theorem E_move : ∀ e ∈ E, e.2.2.1 ≠ 0 ∨ e.2.2.2 ≠ 0 ∨ e.1 ≠ e.2.1 := by decide +kernel

theorem adj_of_mem (e : Fin 30 × Fin 30 × ℤ × ℤ) (he : e ∈ E) (x y : ℤ) :
    G.Adj (x, y, e.1) (x + e.2.2.1, y + e.2.2.2, e.2.1) := by
  rw [G, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl ⟨e, he, rfl, rfl, rfl, rfl⟩⟩
  intro h
  simp only [Prod.mk.injEq] at h
  rcases E_move e he with h' | h' | h' <;> omega

theorem shift (x y : ℤ) (e : Fin 30 × Fin 30 × ℤ × ℤ) (j : Fin 6) :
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

theorem farkas (x y : ℤ) (s : Fin 30) (a1 b1 a2 b2 a3 b3 i0 : Fin 6) (t1 t2 t3 r l1 l2 l3 l0 : ℤ)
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

def fd (i j : Fin 6) (f : ℕ) : ℤ := tget 2425401980699025943718169984274638689435866726229425566281622866318580513664252838715621084904224361550495330203323622515224283845643177618730383126673789006286631094676935603373735936 3 0 ((i.val * 6 + j.val) * 6 + f)
def fk1 (i j : Fin 6) : Fin 6 := ⟨(fd i j 0).toNat % 6, Nat.mod_lt _ (by norm_num)⟩
def fk2 (i j : Fin 6) : Fin 6 := ⟨(fd i j 1).toNat % 6, Nat.mod_lt _ (by norm_num)⟩
def fm1 (i j : Fin 6) : ℤ := fd i j 2
def fm2 (i j : Fin 6) : ℤ := fd i j 3
def fm0 (i j : Fin 6) : ℤ := fd i j 4
def fmj (i j : Fin 6) : ℤ := fd i j 5

def srcv (p : ℕ) : ℕ := (tget 5159803724696076769059950429598111270519468020898684272156447910609855309466310060481861477988170464981015447120188328254707648973138305314979562899767049860615140637746741433373967001939122081085401278876293364973568 5 0 p).toNat
def dlv (p : ℕ) (j : Fin 6) : ℤ := tget 3878577966148194138973439410260299276619747692610188657021685914252835546053052115930109153844703829455437878154904804132444902787735330805668189021999014316923644695132034891444250535197614789317974234820315790462408921618326641431016697394258554190476492914605044547555730712611689291332706759195723490250307014598830981253062221512352545011053184417211664067104538938025222779332195651599630496841497048172812580300943867104644288511802624020225836341232315129570107671241467171837372585555972968212732733973624546960 2 1 (p * 6 + j.val)

def nxt (i : Fin 6) : Fin 6 := ⟨(i.val + 1) % 6, Nat.mod_lt _ (by norm_num)⟩
def prv (i : Fin 6) : Fin 6 := ⟨(i.val + 5) % 6, Nat.mod_lt _ (by norm_num)⟩
def nonadj (i j : Fin 6) : Prop := j ≠ i ∧ j ≠ nxt i ∧ j ≠ prv i
instance : DecidableRel nonadj := fun i j => by unfold nonadj; infer_instance

def farXY (i j : Fin 6) : Bool :=
  decide (0 ≤ fm1 i j ∧ 0 ≤ fm2 i j ∧ 0 ≤ fmj i j ∧ 0 ≤ fm0 i j ∧
    fm1 i j * (Ac (fk1 i j) - Ac i) + fm2 i j * (Ac (fk2 i j) - Ac i) + fmj i j * (Ac i - Ac j) - fm0 i j * Ac i = 0 ∧
    fm1 i j * (Bc (fk1 i j) - Bc i) + fm2 i j * (Bc (fk2 i j) - Bc i) + fmj i j * (Bc i - Bc j) - fm0 i j * Bc i = 0)

def farC (s : Fin 30) (i j : Fin 6) : Bool :=
  decide (0 < fm1 i j * (Cc s (fk1 i j) - Cc s i - 0) + fm2 i j * (Cc s (fk2 i j) - Cc s i - 0) +
    fmj i j * (Cc s i - Cc s j - 1) + fm0 i j * (3 - Cc s i))

def dlOK : Bool :=
  (List.range 144).all fun p => decide (srcv p = (E.getD p (0, 0, 0, 0)).1.val) &&
    (List.finRange 6).all fun j => decide (dlv p j = dl (E.getD p (0, 0, 0, 0)) j)

theorem far (s : Fin 30) (i j : Fin 6) (hxy : farXY i j = true) (hc0 : farC s i j = true) (x y : ℤ)
    (h : F (x, y, s) = pot (x, y, s) i) (hF : 2 < F (x, y, s)) :
    pot (x, y, s) j ≤ pot (x, y, s) i + (-2) := by
  by_contra hc
  have q := of_decide_eq_true hxy
  exact farkas x y s (fk1 i j) i (fk2 i j) i i j i 0 0 1 3 (fm1 i j) (fm2 i j) (fmj i j) (fm0 i j)
    ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2, of_decide_eq_true hc0⟩
    (pair_of (le_F _ _) h) (pair_of (le_F _ _) h) (not_pair2 hc) (bound_of hF h)

def scl (d : ℤ) : Fin 3 := if 2 ≤ d then 2 else if d = 1 then 1 else 0
theorem scl_le (d : ℤ) (hd : 0 ≤ d) : ((scl d).val : ℤ) ≤ d := by
  have e2 : ((2 : Fin 3).val : ℤ) = 2 := rfl; have e1 : ((1 : Fin 3).val : ℤ) = 1 := rfl; have e0 : ((0 : Fin 3).val : ℤ) = 0 := rfl
  unfold scl; split_ifs <;> omega
theorem scl_eq (d : ℤ) (hd : 0 ≤ d) (h1 : (scl d).val ≤ 1) : d = (scl d).val := by
  have e2 : (2 : Fin 3).val = 2 := rfl; have e1 : (1 : Fin 3).val = 1 := rfl; have e0 : (0 : Fin 3).val = 0 := rfl
  unfold scl at *; split_ifs at * <;> omega

def ruleT : ℕ := 12255520330343755381042561635656232103703491252356196206957902046833720542816773259525569950563387506641361509213048332075355632626883184927915128271880356063863905874409846719897239568339018695284774592135739069745286186169483670693066509767230100970671367956337525640681600347510771734388502169712389480922047396093962453227134888053800893646779725620747726855289378461353872968747281172673730207914423088202794783414857460740248418684115619260075184187949653094747652799862330741543785757687629101072503408396616700102055805802732340958640257772873147216870500065979322436567739211270288596470377430794407371306986106727881703774930814542186986620689014396249004145629372261692231222504057278263902392461049740081672106871738255437793213905999584130113228828148965287646029684874208691165201139828136705095051046469310823807028442598255251273985562294182633106130139003826335668207447426738752574030375701231842394634912488742503084612655443132567678182001907114971657366694806809775605334660596042341974505412116159420559523207114492053933480148400145887420645175612086513217081777867032073186467573603846527921301985883819713647622128805560438068001639030175237799270476612980820169408563478029022234770611010713727861223615091009767825600305011858946893300746096074702847924934322542897791173840739037050150257893660786059931765984291373035190490330121480534184815689624675096382983448851632618633267465834051499233775794172040920878526533847464849455985329476829133291821415479860643974962960089477444830967222152495456027122541479007206571089728169718225837218789443958599237432095578010249396482570045159089248584975200681237872205916313702332518879124686595407759889299710856979098104093894211909972151752637548714037886626254150595207077750022025103221903947557503616696254563774793342963640506188358299926516787728811063585554722287708877597847162642590008320186210432843264412863114788684133773299419826788567084570418421172217792972686917159628318166779286448579117844840474726077924782849353216600968364748878159672615168259855258880525263183717262932251121786675533514873246812055446217507443368092067267987852300823368342602748095454242748760168870654615616571636981545636254100083443515536568317223776472561926918236238882336365707055722407188958689841229138271524087376429034246129051010646887577557327780509127533900605685095775436266241870592557925526914574935553738251044079215588267414356198644049697151671009865003618933887348395653068506487941808645102810454730802748392961299074401998045924858903875214227908768593969177334327001151054720668825126850999014977886407696839481247419494662059583001915203033795844051065996806739549325285248823094370467756608564851287903725763811106050181470585451936550534980798934036411451191563326643407720733452024264230568871559155104891457642430476881729807925446702392421403648032391862636929418341883823451692855855015816344565438990248925812833405356501027114409801597606974172278146639182017605866709343115054535814662342366115607260695389910613373394986638201532858204400742332362157544005521888272424274403357576255159836519919209308433265543103820055020086648038771966732415913342249907251319407023545717809014568920366749073939607989187219700505108559202066860890950396389875998956893916605164012622199693662039717020954059795884747740657057288282290450636961249684589146364614962196465138651207500945906465823255370396838112244519379876608333109948517648203277148126205891583076093814493362207616177026630902814685100367574782328014135079381715952371559902604145578632014258980287911992277071186740721017742090871142174576842969421499403798737959716603980456889480289159612650773288962386444355070450108288198420736200095201851463994838874022202977233824290870864228159747354993088509581157658294212955491324083720738639244619400337832187434357105035820916169525725128467204245777637236893985177562567428731924323264100966051348625
def ruleV : ℕ := 27388023391918434478812851256529079131511713786911442535765376366510847566798322648667616685882632567577122517298808205689784346227316414232654288273522612183853121998447419566846237976732317679154428143399296144566147742774866054271625247531363241018205838742006846816952247811820541005413035157582307776478486881168417818708152368522400666197087347323209845086106801298644646488244266171678594813674208699812799298221603897603020999728152304177045066894813187357613254958095709068279839957512316427783911997443209731700168890981338592888259647640136809792677370310787861135643808482631405720747322925087036966516075943170067742493035688480425019473806071147045140156632554267252106954046967170996918522409795661202339806215901878132260466315700509950279989596473992879345011755880658911468590090074694316951824718209812588834666495808740941564453435738132555044031667949017064354830782522016811649588444575691615120470396566927629673527325949669050288993228769494986870080401361265445195463355580955394591438424376252460685775667657223840294859272862149197178651929201081134064244211990122490102964060982607609027496743046243898273765305367909577147028332744105538939660787921656326863601239143591283160102993530220511511483296840508952343877886197109159262555375066667105631750113208941744640207425578230070390489253420410258921276568704598200182839479998034929003945321650356815730669186314094995745953719784717759686352392953660766328565474524180860788253493920659672521193299732769373257191082832445862522781738382285821468370770274606188179728571252052204025001093379843778156891463950969180452439044341510462294785375744627882691877452259037711450127294950494589128180156511461956650557047488546219270380948457069344286746380869546091325600667906946842874934828461794405437014523570786760124373026845498307303341315637891500300936897540523506273534332231608387891101601260353889918591583229167726523915545174999977039451937728506854835031811521941001669517794703043798892506092403705440165085584786488688020826718205393028728108845950743872234720679876114946658582430607920563208551838395518979311871166616449318912
def ruleW (s k : ℕ) : ℕ := ruleV >>> (48 * (ruleT >>> (8 * (s * 54 + k)) % 2 ^ 8)) % 2 ^ 48

def rd (s : Fin 30) (i : Fin 6) (c1 c2 : Fin 3) (f : ℕ) : ℤ :=
  tget (ruleW s.val (((i.val * 3 + c1.val) * 3 + c2.val))) 8 0 f
def rk (s : Fin 30) (i : Fin 6) (c1 c2 : Fin 3) : ℕ := (rd s i c1 c2 0).toNat
def re (s : Fin 30) (i : Fin 6) (c1 c2 : Fin 3) : ℕ := (rd s i c1 c2 1).toNat
def r1 (s : Fin 30) (i : Fin 6) (c1 c2 : Fin 3) : ℤ := rd s i c1 c2 2
def r2 (s : Fin 30) (i : Fin 6) (c1 c2 : Fin 3) : ℤ := rd s i c1 c2 3
def r0 (s : Fin 30) (i : Fin 6) (c1 c2 : Fin 3) : ℤ := rd s i c1 c2 4
def rg (s : Fin 30) (i : Fin 6) (c1 c2 : Fin 3) : ℤ := rd s i c1 c2 5

def ruleOK (s : Fin 30) (i : Fin 6) (c1 c2 : Fin 3) : Bool :=
  if rk s i c1 c2 = 0 then
    decide (re s i c1 c2 < 144 ∧ srcv (re s i c1 c2) = s.val ∧ dlv (re s i c1 c2) i ≤ -1 ∧
      dlv (re s i c1 c2) (nxt i) ≤ (c1.val : ℤ) - 1 ∧ dlv (re s i c1 c2) (prv i) ≤ (c2.val : ℤ) - 1)
  else if rk s i c1 c2 = 1 then
    decide (c1.val ≤ 1 ∧ c2.val ≤ 1 ∧ 0 < r0 s i c1 c2 ∧
      r1 s i c1 c2 * (Ac i - Ac (nxt i)) + r2 s i c1 c2 * (Ac i - Ac (prv i)) = r0 s i c1 c2 * Ac i ∧
      r1 s i c1 c2 * (Bc i - Bc (nxt i)) + r2 s i c1 c2 * (Bc i - Bc (prv i)) = r0 s i c1 c2 * Bc i ∧
      r1 s i c1 c2 * ((c1.val : ℤ) - (Cc s i - Cc s (nxt i))) +
        r2 s i c1 c2 * ((c2.val : ℤ) - (Cc s i - Cc s (prv i))) + r0 s i c1 c2 * Cc s i ≤ r0 s i c1 c2 * 2)
  else if rk s i c1 c2 = 2 then
    decide (c1.val ≤ 1 ∧ rg s i c1 c2 ∣ Ac i - Ac (nxt i) ∧ rg s i c1 c2 ∣ Bc i - Bc (nxt i) ∧
      ¬ rg s i c1 c2 ∣ (c1.val : ℤ) - (Cc s i - Cc s (nxt i)))
  else if rk s i c1 c2 = 3 then
    decide (c2.val ≤ 1 ∧ rg s i c1 c2 ∣ Ac i - Ac (prv i) ∧ rg s i c1 c2 ∣ Bc i - Bc (prv i) ∧
      ¬ rg s i c1 c2 ∣ (c2.val : ℤ) - (Cc s i - Cc s (prv i)))
  else false

theorem tables_ok : (∀ i j, nonadj i j → farXY i j = true) ∧ (∀ s i j, nonadj i j → farC s i j = true) ∧
    dlOK = true ∧ (∀ s i c1 c2, ruleOK s i c1 c2 = true) := by decide +kernel

theorem edge_at (p : ℕ) (hp : p < 144) :
    srcv p = (E.getD p (0, 0, 0, 0)).1.val ∧ ∀ j, dlv p j = dl (E.getD p (0, 0, 0, 0)) j := by
  have h := tables_ok.2.2.1; unfold dlOK at h
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, List.mem_finRange, forall_const] at h
  exact h p hp

theorem point_contra (x y : ℤ) (s : Fin 30) (i : Fin 6) (c1 c2 : ℤ) (u1 u2 u0 : ℤ) (hu0 : 0 < u0)
    (ha : u1 * (Ac i - Ac (nxt i)) + u2 * (Ac i - Ac (prv i)) = u0 * Ac i)
    (hb : u1 * (Bc i - Bc (nxt i)) + u2 * (Bc i - Bc (prv i)) = u0 * Bc i)
    (hc : u1 * (c1 - (Cc s i - Cc s (nxt i))) + u2 * (c2 - (Cc s i - Cc s (prv i))) + u0 * Cc s i ≤ u0 * 2)
    (e1 : pot (x, y, s) i - pot (x, y, s) (nxt i) = c1) (e2 : pot (x, y, s) i - pot (x, y, s) (prv i) = c2)
    (hF : 2 < pot (x, y, s) i) : False := by
  have m1 : u1 * (pot (x, y, s) i - pot (x, y, s) (nxt i)) = u1 * c1 := by rw [e1]
  have m2 : u2 * (pot (x, y, s) i - pot (x, y, s) (prv i)) = u2 * c2 := by rw [e2]
  have key := mul_lt_mul_of_pos_left hF hu0
  have ha' : (u1 * (Ac i - Ac (nxt i)) + u2 * (Ac i - Ac (prv i))) * x = u0 * Ac i * x := by rw [ha]
  have hb' : (u1 * (Bc i - Bc (nxt i)) + u2 * (Bc i - Bc (prv i))) * y = u0 * Bc i * y := by rw [hb]
  simp only [pot] at m1 m2 key
  nlinarith [ha', hb', m1, m2, key, hc]

theorem dvd_contra (x y : ℤ) (a b c g : ℤ) (ha : g ∣ a) (hb : g ∣ b) (hc : ¬ g ∣ c) (e : a * x + b * y = c) : False :=
  hc (e ▸ dvd_add (dvd_mul_of_dvd_left ha x) (dvd_mul_of_dvd_left hb y))

theorem far_step (s : Fin 30) (i : Fin 6) (x y : ℤ) (h : F (x, y, s) = pot (x, y, s) i)
    (hF : 2 < F (x, y, s)) : ∃ w, G.Adj (x, y, s) w ∧ F w + 1 = F (x, y, s) := by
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

theorem far_desc (v : V) (hF : 2 < F v) : ∃ w, G.Adj v w ∧ F w + 1 = F v := by
  obtain ⟨x, y, s⟩ := v; obtain ⟨i, hi⟩ := exists_F (x, y, s); exact far_step s i x y hi hF

theorem Cbound : ∀ s : Fin 30, ∀ j : Fin 6, -7 ≤ Cc s j ∧ Cc s j ≤ 7 := by decide +kernel

theorem box_pairs : 1 * Ac 2 + 0 * Ac 2 = 6 ∧ 1 * Bc 2 + 0 * Bc 2 = 0 ∧
    1 * Ac 5 + 0 * Ac 5 = (-6) ∧ 1 * Bc 5 + 0 * Bc 5 = 0 ∧
    1 * Ac 4 + 0 * Ac 4 = 0 ∧ 1 * Bc 4 + 0 * Bc 4 = 6 ∧
    1 * Ac 1 + 0 * Ac 1 = 0 ∧ 1 * Bc 1 + 0 * Bc 1 = (-6) := by
  decide +kernel

theorem coord_le (x y : ℤ) (s : Fin 30) :
    6 * x ≤ 1 * F (x, y, s) + 7 ∧
    6 * (-x) ≤ 1 * F (x, y, s) + 7 ∧
    6 * y ≤ 1 * F (x, y, s) + 7 ∧
    6 * (-y) ≤ 1 * F (x, y, s) + 7 := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := box_pairs
  have e0 : 1 * pot (x, y, s) 2 + 0 * pot (x, y, s) 2 = 6 * x + 1 * Cc s 2 + 0 * Cc s 2 := by simp only [pot]; linear_combination x * p1 + y * p2
  have q0 := le_F (x, y, s) 2; have r0 := le_F (x, y, s) 2; have k0 := Cbound s 2; have l0 := Cbound s 2
  have e1 : 1 * pot (x, y, s) 5 + 0 * pot (x, y, s) 5 = 6 * (-x) + 1 * Cc s 5 + 0 * Cc s 5 := by simp only [pot]; linear_combination x * p3 + y * p4
  have q1 := le_F (x, y, s) 5; have r1 := le_F (x, y, s) 5; have k1 := Cbound s 5; have l1 := Cbound s 5
  have e2 : 1 * pot (x, y, s) 4 + 0 * pot (x, y, s) 4 = 6 * y + 1 * Cc s 4 + 0 * Cc s 4 := by simp only [pot]; linear_combination x * p5 + y * p6
  have q2 := le_F (x, y, s) 4; have r2 := le_F (x, y, s) 4; have k2 := Cbound s 4; have l2 := Cbound s 4
  have e3 : 1 * pot (x, y, s) 1 + 0 * pot (x, y, s) 1 = 6 * (-y) + 1 * Cc s 1 + 0 * Cc s 1 := by simp only [pot]; linear_combination x * p7 + y * p8
  have q3 := le_F (x, y, s) 1; have r3 := le_F (x, y, s) 1; have k3 := Cbound s 1; have l3 := Cbound s 1
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem farkas_ub (x y : ℤ) (s : Fin 30) (a1 a2 a3 : Fin 6) (t l1 l2 l3 : ℤ)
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
  exact farkas_ub x y 0 0 3 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg1 (x y : ℤ) : 0 ≤ F (x, y, 1) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 1) k).trans (show F (x, y, 1) ≤ -1 by omega)
  exact farkas_ub x y 1 0 3 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg2 (x y : ℤ) : 0 ≤ F (x, y, 2) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 2) k).trans (show F (x, y, 2) ≤ -1 by omega)
  exact farkas_ub x y 2 0 3 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg3 (x y : ℤ) : 0 ≤ F (x, y, 3) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 3) k).trans (show F (x, y, 3) ≤ -1 by omega)
  exact farkas_ub x y 3 0 3 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg4 (x y : ℤ) : 0 ≤ F (x, y, 4) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 4) k).trans (show F (x, y, 4) ≤ -1 by omega)
  exact farkas_ub x y 4 0 3 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg5 (x y : ℤ) : 0 ≤ F (x, y, 5) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 5) k).trans (show F (x, y, 5) ≤ -1 by omega)
  exact farkas_ub x y 5 0 3 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg6 (x y : ℤ) : 0 ≤ F (x, y, 6) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 6) k).trans (show F (x, y, 6) ≤ -1 by omega)
  exact farkas_ub x y 6 0 3 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg7 (x y : ℤ) : 0 ≤ F (x, y, 7) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 7) k).trans (show F (x, y, 7) ≤ -1 by omega)
  exact farkas_ub x y 7 0 3 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg8 (x y : ℤ) : 0 ≤ F (x, y, 8) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 8) k).trans (show F (x, y, 8) ≤ -1 by omega)
  exact farkas_ub x y 8 0 3 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg9 (x y : ℤ) : 0 ≤ F (x, y, 9) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 9) k).trans (show F (x, y, 9) ≤ -1 by omega)
  exact farkas_ub x y 9 0 3 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg10 (x y : ℤ) : 0 ≤ F (x, y, 10) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 10) k).trans (show F (x, y, 10) ≤ -1 by omega)
  exact farkas_ub x y 10 0 3 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg11 (x y : ℤ) : 0 ≤ F (x, y, 11) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 11) k).trans (show F (x, y, 11) ≤ -1 by omega)
  exact farkas_ub x y 11 0 3 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg12 (x y : ℤ) : 0 ≤ F (x, y, 12) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 12) k).trans (show F (x, y, 12) ≤ -1 by omega)
  exact farkas_ub x y 12 0 3 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg13 (x y : ℤ) : 0 ≤ F (x, y, 13) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 13) k).trans (show F (x, y, 13) ≤ -1 by omega)
  exact farkas_ub x y 13 0 3 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg14 (x y : ℤ) : 0 ≤ F (x, y, 14) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 14) k).trans (show F (x, y, 14) ≤ -1 by omega)
  exact farkas_ub x y 14 0 3 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg15 (x y : ℤ) : 0 ≤ F (x, y, 15) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 15) k).trans (show F (x, y, 15) ≤ -1 by omega)
  exact farkas_ub x y 15 0 3 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg16 (x y : ℤ) : 0 ≤ F (x, y, 16) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 16) k).trans (show F (x, y, 16) ≤ -1 by omega)
  exact farkas_ub x y 16 0 3 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg17 (x y : ℤ) : 0 ≤ F (x, y, 17) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 17) k).trans (show F (x, y, 17) ≤ -1 by omega)
  exact farkas_ub x y 17 0 3 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg18 (x y : ℤ) : 0 ≤ F (x, y, 18) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 18) k).trans (show F (x, y, 18) ≤ -1 by omega)
  exact farkas_ub x y 18 0 3 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg19 (x y : ℤ) : 0 ≤ F (x, y, 19) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 19) k).trans (show F (x, y, 19) ≤ -1 by omega)
  exact farkas_ub x y 19 0 3 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg20 (x y : ℤ) : 0 ≤ F (x, y, 20) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 20) k).trans (show F (x, y, 20) ≤ -1 by omega)
  exact farkas_ub x y 20 0 3 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg21 (x y : ℤ) : 0 ≤ F (x, y, 21) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 21) k).trans (show F (x, y, 21) ≤ -1 by omega)
  exact farkas_ub x y 21 0 3 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg22 (x y : ℤ) : 0 ≤ F (x, y, 22) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 22) k).trans (show F (x, y, 22) ≤ -1 by omega)
  exact farkas_ub x y 22 0 3 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg23 (x y : ℤ) : 0 ≤ F (x, y, 23) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 23) k).trans (show F (x, y, 23) ≤ -1 by omega)
  exact farkas_ub x y 23 0 3 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg24 (x y : ℤ) : 0 ≤ F (x, y, 24) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 24) k).trans (show F (x, y, 24) ≤ -1 by omega)
  exact farkas_ub x y 24 0 3 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg25 (x y : ℤ) : 0 ≤ F (x, y, 25) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 25) k).trans (show F (x, y, 25) ≤ -1 by omega)
  exact farkas_ub x y 25 0 3 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg26 (x y : ℤ) : 0 ≤ F (x, y, 26) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 26) k).trans (show F (x, y, 26) ≤ -1 by omega)
  exact farkas_ub x y 26 0 3 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg27 (x y : ℤ) : 0 ≤ F (x, y, 27) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 27) k).trans (show F (x, y, 27) ≤ -1 by omega)
  exact farkas_ub x y 27 0 3 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg28 (x y : ℤ) : 0 ≤ F (x, y, 28) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 28) k).trans (show F (x, y, 28) ≤ -1 by omega)
  exact farkas_ub x y 28 0 3 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)
theorem F_nonneg29 (x y : ℤ) : 0 ≤ F (x, y, 29) := by
  by_contra hc
  have u := fun k => (le_F (x, y, 29) k).trans (show F (x, y, 29) ≤ -1 by omega)
  exact farkas_ub x y 29 0 3 0 (-1) 1 1 0 (by decide +kernel) (u _) (u _) (u _)

theorem F_nonneg (v : V) : 0 ≤ F v :=
  cls (fun s => 0 ≤ F (v.1, v.2.1, s)) (F_nonneg0 v.1 v.2.1) (F_nonneg1 v.1 v.2.1) (F_nonneg2 v.1 v.2.1) (F_nonneg3 v.1 v.2.1) (F_nonneg4 v.1 v.2.1) (F_nonneg5 v.1 v.2.1) (F_nonneg6 v.1 v.2.1) (F_nonneg7 v.1 v.2.1) (F_nonneg8 v.1 v.2.1) (F_nonneg9 v.1 v.2.1) (F_nonneg10 v.1 v.2.1) (F_nonneg11 v.1 v.2.1) (F_nonneg12 v.1 v.2.1) (F_nonneg13 v.1 v.2.1) (F_nonneg14 v.1 v.2.1) (F_nonneg15 v.1 v.2.1) (F_nonneg16 v.1 v.2.1) (F_nonneg17 v.1 v.2.1) (F_nonneg18 v.1 v.2.1) (F_nonneg19 v.1 v.2.1) (F_nonneg20 v.1 v.2.1) (F_nonneg21 v.1 v.2.1) (F_nonneg22 v.1 v.2.1) (F_nonneg23 v.1 v.2.1) (F_nonneg24 v.1 v.2.1) (F_nonneg25 v.1 v.2.1) (F_nonneg26 v.1 v.2.1) (F_nonneg27 v.1 v.2.1) (F_nonneg28 v.1 v.2.1) (F_nonneg29 v.1 v.2.1) v.2.2

theorem near_box (x y : ℤ) (s : Fin 30) (hF : F (x, y, s) ≤ 2) :
    (-1) ≤ x ∧ x ≤ 1 ∧ (-1) ≤ y ∧ y ≤ 1 := by
  obtain ⟨b1, b2, b3, b4⟩ := coord_le x y s; omega

def hint (a b s : ℕ) : ℕ := 10407256537966484241038759603024953747300849414494966087847418650797675829703528027627855839364670874894347084179740810220306470955617708642970000087847857841251491493617635100881008815027660308033861714170167675695031485994622137417155990157652031122980993103607460646515450713797806315921901806851262386293868899243830258607401108563411699489341980036665670405178498405632890472802183241576612051017541137079882745684738029881313852165314031069768269742859492302100524063641927916890059092812749935443382600944988423808383713280 >>> (8 * ((a * 3 + b) * 30 + s)) % 2 ^ 8

def nearOK : Bool :=
  (List.range 3).all fun a => (List.range 3).all fun b => (List.finRange 30).all fun s =>
    decide (2 < F ((a : ℤ) + (-1), (b : ℤ) + (-1), s)) ||
      decide (((a : ℤ) + (-1), (b : ℤ) + (-1), s) = v0) ||
      decide (hint a b s.val < 144 ∧ (E.getD (hint a b s.val) (0, 0, 0, 0)).1 = s ∧
        F ((a : ℤ) + (-1) + (E.getD (hint a b s.val) (0, 0, 0, 0)).2.2.1,
          (b : ℤ) + (-1) + (E.getD (hint a b s.val) (0, 0, 0, 0)).2.2.2,
          (E.getD (hint a b s.val) (0, 0, 0, 0)).2.1) + 1 = F ((a : ℤ) + (-1), (b : ℤ) + (-1), s))

theorem nearOK_eq : nearOK = true := by decide +kernel

theorem near_desc (v : V) (hF : F v ≤ 2) (hv : v ≠ v0) : ∃ w, G.Adj v w ∧ F w + 1 = F v := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨hx1, hx2, hy1, hy2⟩ := near_box x y s hF
  have h := nearOK_eq; unfold nearOK at h
  simp only [List.all_eq_true, List.mem_range, List.mem_finRange, forall_const] at h
  have h' := h (x - (-1)).toNat (by omega) (y - (-1)).toNat (by omega) s
  have ex : (((x - (-1)).toNat : ℕ) : ℤ) + (-1) = x := by omega
  have ey : (((y - (-1)).toNat : ℕ) : ℤ) + (-1) = y := by omega
  rw [ex, ey] at h'
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h'
  rcases h' with (h1 | h1) | ⟨hlen, hs, hfe⟩
  · omega
  · exact absurd h1 hv
  · have he : E.getD (hint (x - (-1)).toNat (y - (-1)).toNat s.val) (0, 0, 0, 0) ∈ E := by
      rw [List.getD_eq_getElem _ _ hlen]; exact List.getElem_mem hlen
    generalize E.getD (hint (x - (-1)).toNat (y - (-1)).toNat s.val) (0, 0, 0, 0) = e at he hs hfe
    subst hs; exact ⟨_, adj_of_mem e he x y, hfe⟩

theorem desc (v : V) (hv : v ≠ v0) : ∃ w, G.Adj v w ∧ F w + 1 = F v := by
  by_cases hF : F v ≤ 2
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

def gcN (k : ℕ) : ℤ := ctab 224694 3 0 k
def gc (i : Fin 6) : ℤ := gcN i.val
def ApN (k : ℕ) : ℤ := ctab 420 2 1 k
def Ap (i : Fin 6) : ℤ := ApN i.val
def BpN (k : ℕ) : ℤ := ctab 1680 2 1 k
def Bp (i : Fin 6) : ℤ := BpN i.val
def alN (k : ℕ) : ℤ := ctab 357 2 1 k
def al (i : Fin 6) : ℤ := alN i.val
def beN (k : ℕ) : ℤ := ctab 1680 2 1 k
def be (i : Fin 6) : ℤ := beN i.val

theorem prim : ∀ i : Fin 6, Ac i = gc i * Ap i ∧ Bc i = gc i * Bp i ∧ 0 < gc i ∧
    al i * Ap i + be i * Bp i = 1 := by decide +kernel

def Dm (i j : Fin 6) : ℤ := Ac j * Bp i - Bc j * Ap i
def ka (i j : Fin 6) : ℤ := Ac j * al i + Bc j * be i
theorem orient : ∀ i : Fin 6, 0 < Dm i (i - 1) ∧ Dm i (i + 1) < 0 := by decide +kernel

def par (s : Fin 30) (i : Fin 6) (c u : ℤ) : V := (al i * c + Bp i * u, be i * c - Ap i * u, s)
theorem pot_par (s : Fin 30) (i j : Fin 6) (c u : ℤ) : pot (par s i c u) j = ka i j * c + Dm i j * u + Cc s j := by
  simp only [pot, par, ka, Dm]; ring
theorem par_inv (v : V) (i : Fin 6) : v = par v.2.2 i (Ap i * v.1 + Bp i * v.2.1) (be i * v.1 - al i * v.2.1) := by
  obtain ⟨x, y, s⟩ := v; have hb := (prim i).2.2.2; simp only [par, Prod.mk.injEq, and_true]
  constructor
  · linear_combination (-x) * hb
  · linear_combination (-y) * hb
theorem pot_lev (v : V) (i : Fin 6) : pot v i = gc i * (Ap i * v.1 + Bp i * v.2.1) + Cc v.2.2 i := by
  obtain ⟨h1, h2, -, -⟩ := prim i; simp only [pot]; rw [h1, h2]; ring
theorem par_inj (s : Fin 30) (i : Fin 6) (c : ℤ) : Function.Injective (par s i c) := by
  intro u u' h; simp only [par, Prod.mk.injEq] at h; have hb := (prim i).2.2.2
  have h1 : Bp i * (u - u') = 0 := by linarith [h.1]
  have h2 : Ap i * (u - u') = 0 := by linarith [h.2.1]
  have h3 : (u - u') = (u - u') * (al i * Ap i + be i * Bp i) := by rw [hb, mul_one]
  have : u - u' = 0 := by rw [h3]; linear_combination (al i) * h2 + (be i) * h1
  linarith

theorem F_attained (v : V) : ∃ k : Fin 6, pot v k = F v := by
  by_contra hne
  have h : ∀ k, pot v k ≤ F v - 1 := fun k => by have h1 := le_F v k; have h2 : pot v k ≠ F v := fun e => hne ⟨k, e⟩; omega
  have := F_le v (F v - 1) (h 0) (h 1) (h 2) (h 3) (h 4) (h 5); omega
noncomputable def fi (v : V) : Fin 6 := Fin.find (fun k => pot v k = F v) (F_attained v)
theorem fi_spec (v : V) : pot v (fi v) = F v ∧ ∀ j, j < fi v → pot v j < F v :=
  ⟨Fin.find_spec (F_attained v), fun j hj => lt_of_le_of_ne (le_F v j) (Fin.find_min (F_attained v) hj)⟩
theorem fi_iff (v : V) (i : Fin 6) : fi v = i ↔ pot v i = F v ∧ ∀ j, j < i → pot v j < F v := by
  constructor
  · rintro rfl; exact fi_spec v
  · rintro ⟨h1, h2⟩; obtain ⟨g1, g2⟩ := fi_spec v
    rcases lt_trichotomy (fi v) i with h | h | h
    · exact absurd g1 (ne_of_lt (h2 _ h))
    · exact h
    · exact absurd h1 (ne_of_lt (g2 _ h))
theorem ite01 (c : Prop) [Decidable c] : (0 : ℤ) ≤ (if c then 1 else 0) ∧ (if c then 1 else 0 : ℤ) ≤ 1 := by split_ifs <;> norm_num
theorem piece_iff (v : V) (i : Fin 6) (n : ℤ) :
    (F v = n ∧ fi v = i) ↔ (pot v i = n ∧ ∀ j, pot v j ≤ n - (if j < i then 1 else 0)) := by
  rw [fi_iff]; constructor
  · rintro ⟨rfl, h1, h2⟩; refine ⟨h1, fun j => ?_⟩; split_ifs with hj
    · have := h2 j hj; omega
    · have := le_F v j; omega
  · rintro ⟨h1, h2⟩
    have h3 : ∀ j, pot v j ≤ n := fun j => le_trans (h2 j) (sub_le_self n (ite01 _).1)
    have hF : F v = n := le_antisymm (F_le_all v n h3) (h1 ▸ le_F v i)
    refine ⟨hF, hF ▸ h1, fun j hj => ?_⟩; have := h2 j; rw [if_pos hj] at this; omega

def cf1N (k : ℕ) : ℤ := ctab 189090738324205994304 2 0 k
def cf1 (i : Fin 6) (j : Fin 6) : ℤ := cf1N (j.val + 6 * i.val)
def cf2N (k : ℕ) : ℤ := ctab 119911296021285044304 2 0 k
def cf2 (i : Fin 6) (j : Fin 6) : ℤ := cf2N (j.val + 6 * i.val)
def cf3N (k : ℕ) : ℤ := ctab 15159205404 1 0 k
def cf3 (i : Fin 6) (j : Fin 6) : ℤ := cf3N (j.val + 6 * i.val)
def cf0N (k : ℕ) : ℤ := ctab 28 1 0 k
def cf0 (i : Fin 6) (j : Fin 6) : ℤ := cf0N (j.val + 6 * i.val)

def certG (i j : Fin 6) : Prop :=
  let h := i - 1; let k := i + 1
  0 ≤ cf1 i j ∧ 0 ≤ cf2 i j ∧ 0 ≤ cf3 i j ∧ 0 ≤ cf0 i j ∧
    cf1 i j * (Ac h - Ac i) + cf2 i j * (Ac k - Ac i) + cf3 i j * (Ac i - Ac j) - cf0 i j * Ac i = 0 ∧
    cf1 i j * (Bc h - Bc i) + cf2 i j * (Bc k - Bc i) + cf3 i j * (Bc i - Bc j) - cf0 i j * Bc i = 0

def cTN (k : ℕ) : ℤ := ctab 2619744102576691339754039014533426310553536043283064817453689007024267321038879439520849856396343988558415006628411676706369638711288755551653108894879326390544916938699940346401991610640654500341578523334854395036590 4 7 k
def cT (s : Fin 30) (i : Fin 6) : ℤ := cTN (i.val + 6 * s.val)
theorem cT_eq : ∀ s : Fin 30, ∀ i : Fin 6, cT s i = Cc s i := by decide +kernel

def certC (s : Fin 30) (i j : Fin 6) : Prop :=
  let h := i - 1; let k := i + 1
  0 < cf1 i j * (cT s h - cT s i + (if h < i then 1 else 0)) +
    cf2 i j * (cT s k - cT s i + (if k < i then 1 else 0)) + cf3 i j * (cT s i - cT s j) +
    cf0 i j * (1 - cT s i)
instance (i j : Fin 6) : Decidable (certG i j) := by unfold certG; infer_instance
theorem certG_ok : ∀ i j : Fin 6, j ≠ i - 1 → j ≠ i → j ≠ i + 1 → certG i j := by decide +kernel

def certCN (s i j : ℕ) : Prop :=
  0 < cf1N (j + 6 * i) * (cTN ((i + 5) % 6 + 6 * s) - cTN (i + 6 * s) +
      (if (i + 5) % 6 < i then 1 else 0)) +
    cf2N (j + 6 * i) * (cTN ((i + 1) % 6 + 6 * s) - cTN (i + 6 * s) +
      (if (i + 1) % 6 < i then 1 else 0)) +
    cf3N (j + 6 * i) * (cTN (i + 6 * s) - cTN (j + 6 * s)) +
    cf0N (j + 6 * i) * (1 - cTN (i + 6 * s))
instance (s i j : ℕ) : Decidable (certCN s i j) := by unfold certCN; infer_instance
theorem certCN_ok : ∀ s, s < 30 → ∀ i, i < 6 → ∀ j, j < 6 →
    j = (i + 5) % 6 ∨ j = i ∨ j = (i + 1) % 6 ∨ certCN s i j := by decide +kernel
theorem fin_prev : ∀ i : Fin 6, (i - 1).val = (i.val + 5) % 6 := by decide +kernel
theorem fin_next : ∀ i : Fin 6, (i + 1).val = (i.val + 1) % 6 := by decide +kernel
theorem certC_ok (s : Fin 30) (i j : Fin 6) (e1 : j ≠ i - 1) (e2 : j ≠ i) (e3 : j ≠ i + 1) : certC s i j := by
  have a1 := fin_prev i; have a2 := fin_next i
  rcases certCN_ok s.val s.isLt i.val i.isLt j.val j.isLt with h | h | h | h
  · exact absurd (Fin.ext (h.trans a1.symm)) e1
  · exact absurd (Fin.ext h) e2
  · exact absurd (Fin.ext (h.trans a2.symm)) e3
  · show 0 < cf1 i j * (cT s (i - 1) - cT s i + (if i - 1 < i then 1 else 0)) +
      cf2 i j * (cT s (i + 1) - cT s i + (if i + 1 < i then 1 else 0)) +
      cf3 i j * (cT s i - cT s j) + cf0 i j * (1 - cT s i)
    simp only [cf1, cf2, cf3, cf0, cT, Fin.lt_def, a1, a2]; exact h

theorem farkas4 (v : V) (h i k j : Fin 6) (e1 e2 r l1 l2 l3 l0 : ℤ)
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

def lev (s : Fin 30) (i : Fin 6) (n : ℤ) : ℤ := (n - Cc s i) / gc i
theorem lev_mul (s : Fin 30) (i : Fin 6) (n : ℤ) (hd : (n - Cc s i) % gc i = 0) : gc i * lev s i n = n - Cc s i :=
  Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hd)
def Rb (s : Fin 30) (i j : Fin 6) (n : ℤ) : ℤ := n - (if j < i then 1 else 0) - ka i j * lev s i n - Cc s j
def hi (s : Fin 30) (i : Fin 6) (n : ℤ) : ℤ := Rb s i (i - 1) n / Dm i (i - 1)
def lo (s : Fin 30) (i : Fin 6) (n : ℤ) : ℤ := -(Rb s i (i + 1) n / (-Dm i (i + 1)))
theorem pot_le_iff (s : Fin 30) (i j : Fin 6) (n u : ℤ) :
    pot (par s i (lev s i n) u) j ≤ n - (if j < i then 1 else 0) ↔ Dm i j * u ≤ Rb s i j n := by
  rw [pot_par, Rb]; constructor <;> intro h <;> linarith
theorem le_hi_iff (s : Fin 30) (i : Fin 6) (n u : ℤ) : u ≤ hi s i n ↔ Dm i (i - 1) * u ≤ Rb s i (i - 1) n := by
  rw [hi, Int.le_ediv_iff_mul_le (orient i).1, mul_comm]
theorem lo_le_iff (s : Fin 30) (i : Fin 6) (n u : ℤ) : lo s i n ≤ u ↔ Dm i (i + 1) * u ≤ Rb s i (i + 1) n := by
  have hd : 0 < -Dm i (i + 1) := by linarith [(orient i).2]
  rw [lo, neg_le, Int.le_ediv_iff_mul_le hd]; constructor <;> intro h <;> linarith
theorem ka_self (i : Fin 6) : ka i i = gc i := by obtain ⟨h1, h2, -, hb⟩ := prim i; rw [ka, h1, h2]; linear_combination (gc i) * hb
theorem Dm_self (i : Fin 6) : Dm i i = 0 := by obtain ⟨h1, h2, -, -⟩ := prim i; rw [Dm, h1, h2]; ring
theorem pot_par_self (s : Fin 30) (i : Fin 6) (n u : ℤ) (hd : (n - Cc s i) % gc i = 0) : pot (par s i (lev s i n) u) i = n := by
  rw [pot_par, ka_self, Dm_self, lev_mul s i n hd]; ring

theorem par_piece (s : Fin 30) (i : Fin 6) (n u : ℤ) (hn : 1 ≤ n)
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
  exact farkas4 (par s i (lev s i n) u) (i - 1) i (i + 1) j _ _ 1 _ _ _ _ ⟨c1, c2, c3, c0⟩ cx cy cc
    (by rw [hi']; exact hh) (by rw [hi']; exact hk) f3 (by rw [hi']; exact hn)

noncomputable def Bx (n : ℤ) : Finset V :=
  Finset.Icc (-(1 * n + 4)) (1 * n + 4) ×ˢ
    (Finset.Icc (-(1 * n + 4)) (1 * n + 4) ×ˢ Finset.univ)
theorem mem_Bx (v : V) (n : ℤ) (h : F v ≤ n) : v ∈ Bx n := by
  obtain ⟨x, y, s⟩ := v; obtain ⟨b1, b2, b3, b4⟩ := coord_le x y s; have h0 := F_nonneg (x, y, s)
  simp only [Bx, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true]; omega

noncomputable def PF (s : Fin 30) (i : Fin 6) (n : ℤ) : Finset V := (Bx n).filter (fun v => v.2.2 = s ∧ F v = n ∧ fi v = i)
theorem piece_eq (s : Fin 30) (i : Fin 6) (n : ℤ) (hn : 1 ≤ n) :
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

def inner (s : Fin 30) (i : Fin 6) (n : ℤ) : ℤ := if (n - Cc s i) % gc i = 0 then hi s i n + 1 - lo s i n else 0
theorem card_piece (s : Fin 30) (i : Fin 6) (n : ℤ) (hn : 1 ≤ n) : (PF s i n).card = (inner s i n).toNat := by
  rw [piece_eq s i n hn, inner]; split_ifs
  · rw [Finset.card_image_of_injective _ (par_inj s i _), Int.card_Icc]
  · rfl
noncomputable def cnt (n : ℤ) : ℕ := Set.ncard {v : V | F v = n}
theorem cnt_eq_card (n : ℤ) : cnt n = ((Bx n).filter (fun v => F v = n)).card := by
  rw [cnt, ← Set.ncard_coe_finset]; congr 1; ext v
  simp only [Set.mem_ofPred_eq, Finset.coe_filter]
  exact ⟨fun h => ⟨mem_Bx v n (le_of_eq h), h⟩, fun h => h.2⟩
theorem cnt_eq_sum (n : ℤ) : cnt n = ∑ p : Fin 30 × Fin 6, (PF p.1 p.2 n).card := by
  rw [cnt_eq_card, Finset.card_eq_sum_card_fiberwise (f := fun v => (v.2.2, fi v)) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl (fun p _ => ?_); rw [PF, Finset.filter_filter]; congr 1
  apply Finset.filter_congr; intro v _; constructor
  · rintro ⟨h1, h2⟩; rw [← h2]; exact ⟨rfl, h1, rfl⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h2, by rw [h1, h3]⟩
def S (n : ℤ) : ℤ := ∑ p : Fin 30 × Fin 6, inner p.1 p.2 n

def LqN (k : ℕ) : ℤ := ctab 63 1 0 k
def Lq (i : Fin 6) : ℤ := LqN i.val
def mhN (k : ℕ) : ℤ := ctab 45 1 0 k
def mh (i : Fin 6) : ℤ := mhN i.val
def mkN (k : ℕ) : ℤ := ctab 18 1 0 k
def mk (i : Fin 6) : ℤ := mkN i.val
theorem shift_ok : ∀ i : Fin 6, (6 : ℤ) = gc i * Lq i ∧
    6 - ka i (i - 1) * Lq i = Dm i (i - 1) * mh i ∧
    6 - ka i (i + 1) * Lq i = (-Dm i (i + 1)) * mk i := by decide +kernel
theorem inner_shift (s : Fin 30) (i : Fin 6) (n : ℤ) :
    inner s i (n + 6) = inner s i n + (if (n - Cc s i) % gc i = 0 then mh i + mk i else 0) := by
  obtain ⟨e0, e1, e2⟩ := shift_ok i; have hg := (prim i).2.2.1
  have hx : n + 6 - Cc s i = (n - Cc s i) + gc i * Lq i := by linear_combination e0
  have hm : (n + 6 - Cc s i) % gc i = (n - Cc s i) % gc i := by rw [hx, Int.add_mul_emod_self_left]
  have hl : lev s i (n + 6) = lev s i n + Lq i := by rw [lev, lev, hx, Int.add_mul_ediv_left _ _ (ne_of_gt hg)]
  have r1 : Rb s i (i - 1) (n + 6) = Rb s i (i - 1) n + Dm i (i - 1) * mh i := by rw [← e1]; simp only [Rb, hl]; ring
  have r2 : Rb s i (i + 1) (n + 6) = Rb s i (i + 1) n + (-Dm i (i + 1)) * mk i := by rw [← e2]; simp only [Rb, hl]; ring
  rw [inner, inner, hm]; split_ifs
  · simp only [hi, lo, r1, r2]
    rw [Int.add_mul_ediv_left _ _ (ne_of_gt (orient i).1), Int.add_mul_ediv_left _ _ (ne_of_gt (show 0 < -Dm i (i + 1) by linarith [(orient i).2]))]
    ring
  · ring
def Gs (n : ℤ) : ℤ := ∑ q : Fin 30 × Fin 6, (if (n - Cc q.1 q.2) % gc q.2 = 0 then mh q.2 + mk q.2 else 0)
theorem S_shift (n : ℤ) : S (n + 6) = S n + Gs n := by simp only [S, Gs, inner_shift, Finset.sum_add_distrib]
theorem Gs_periodic (x q : ℤ) : Gs (x + 6 * q) = Gs x := by
  simp only [Gs]; refine Finset.sum_congr rfl (fun r _ => ?_)
  have e : x + 6 * q - Cc r.1 r.2 = (x - Cc r.1 r.2) + gc r.2 * (Lq r.2 * q) := by linear_combination q * (shift_ok r.2).1
  rw [e, Int.add_mul_emod_self_left]
theorem mhk_nonneg : ∀ i : Fin 6, 0 ≤ mh i + mk i := by decide +kernel
def gsN (c : ℕ) (n : ℤ) : ℤ := if (n - cTN c) % gcN (c % 6) = 0 then mhN (c % 6) + mkN (c % 6) else 0
theorem gsN_eq (s : Fin 30) (i : Fin 6) (n : ℤ) : gsN (i.val + 6 * s.val) n = (if (n - Cc s i) % gc i = 0 then mh i + mk i else 0) := by
  have hi := i.isLt; have h : (i.val + 6 * s.val) % 6 = i.val := by omega
  rw [gsN, h, ← cT_eq]; rfl
def GsN (n : ℤ) : ℤ := ((List.range (30 * 6)).map fun c => gsN c n).sum

def uhN (k : ℕ) : ℤ := ctab 200070 3 0 k
def uh (i : Fin 6) : ℤ := uhN i.val
def dhN (k : ℕ) : ℤ := ctab 224694 3 0 k
def dh (i : Fin 6) : ℤ := dhN i.val
def ukN (k : ℕ) : ℤ := ctab 24624 3 0 k
def uk (i : Fin 6) : ℤ := ukN i.val
def dkN (k : ℕ) : ℤ := ctab 224694 3 0 k
def dk (i : Fin 6) : ℤ := dkN i.val
def vhN (k : ℕ) : ℤ := ctab 1887375687936334772039417495116631494661880038293839652463569816097925496119760660871358592706161812197955783445122814569607339709990088757345023625502854095430052792260818231043978964165523883174939472153972788903995 4 8 k
def vh (s : Fin 30) (i : Fin 6) : ℤ := vhN (i.val + 6 * s.val)
def vkN (k : ℕ) : ℤ := ctab 2961611512521849453114335977336174213363115273120405290036319120038988452279799513765650692528673053536118349916405787025313460781782698903497280603688930285818919781142813532818801702507321278536770556671457542290155 4 7 k
def vk (s : Fin 30) (i : Fin 6) : ℤ := vkN (i.val + 6 * s.val)
def levT (s : Fin 30) (i : Fin 6) (n : ℤ) : ℤ := (n - cT s i) / gc i
def innerT (s : Fin 30) (i : Fin 6) (n : ℤ) : ℤ :=
  if (n - cT s i) % gc i = 0 then (uh i * levT s i n + vh s i) / dh i + (uk i * levT s i n + vk s i) / dk i + 1 else 0
theorem tab_ok : ∀ s : Fin 30, ∀ i : Fin 6, uh i = gc i - ka i (i - 1) ∧
    vh s i = Cc s i - Cc s (i - 1) - (if i - 1 < i then 1 else 0) ∧
    dh i = Dm i (i - 1) ∧ uk i = gc i - ka i (i + 1) ∧
    vk s i = Cc s i - Cc s (i + 1) - (if i + 1 < i then 1 else 0) ∧
    dk i = -Dm i (i + 1) := by decide +kernel
theorem inner_eq (s : Fin 30) (i : Fin 6) (n : ℤ) : inner s i n = innerT s i n := by
  have hl : levT s i n = lev s i n := by rw [levT, lev, cT_eq]
  rw [inner, innerT, cT_eq, hl]; split_ifs with hd
  · obtain ⟨e1, e2, e3, e4, e5, e6⟩ := tab_ok s i; have hc := lev_mul s i n hd
    have r1 : Rb s i (i - 1) n = uh i * lev s i n + vh s i := by rw [e1, e2, Rb]; linear_combination (-1 : ℤ) * hc
    have r2 : Rb s i (i + 1) n = uk i * lev s i n + vk s i := by rw [e4, e5, Rb]; linear_combination (-1 : ℤ) * hc
    rw [hi, lo, r1, r2, e3, e6]; ring
  · rfl
def ST (n : ℤ) : ℤ := ∑ p : Fin 30 × Fin 6, innerT p.1 p.2 n
theorem S_eq_ST (n : ℤ) : S n = ST n := by simp only [S, ST, inner_eq]
def innerN (c : ℕ) (n : ℤ) : ℤ :=
  if (n - cTN c) % gcN (c % 6) = 0 then
    (uhN (c % 6) * ((n - cTN c) / gcN (c % 6)) + vhN c) / dhN (c % 6) +
      (ukN (c % 6) * ((n - cTN c) / gcN (c % 6)) + vkN c) / dkN (c % 6) + 1
  else 0
theorem innerN_eq (s : Fin 30) (i : Fin 6) (n : ℤ) : innerN (i.val + 6 * s.val) n = innerT s i n := by
  have hi := i.isLt; have h : (i.val + 6 * s.val) % 6 = i.val := by omega
  rw [innerN, h]; rfl
theorem sum_range_list (f : ℕ → ℤ) (N : ℕ) : ∑ c ∈ Finset.range N, f c = ((List.range N).map f).sum := by
  rw [Finset.sum_eq_multiset_sum, Finset.range_val, ← Multiset.coe_range, Multiset.map_coe, Multiset.sum_coe]
def STN (n : ℤ) : ℤ := ((List.range (30 * 6)).map fun c => innerN c n).sum
theorem ST_eq_STN (n : ℤ) : ST n = STN n := by
  rw [ST, STN, Fintype.sum_equiv finProdFinEquiv (fun q : Fin 30 × Fin 6 => innerT q.1 q.2 n)
    (fun c : Fin (30 * 6) => innerN c.val n) (fun q => (innerN_eq q.1 q.2 n).symm),
    Fin.sum_univ_eq_sum_range (fun c => innerN c n) (30 * 6), sum_range_list]
theorem Gs_eq_GsN (n : ℤ) : Gs n = GsN n := by
  rw [Gs, GsN, Fintype.sum_equiv finProdFinEquiv
    (fun q : Fin 30 × Fin 6 => if (n - Cc q.1 q.2) % gc q.2 = 0 then mh q.2 + mk q.2 else 0)
    (fun c : Fin (30 * 6) => gsN c.val n) (fun q => (gsN_eq q.1 q.2 n).symm),
    Fin.sum_univ_eq_sum_range (fun c => gsN c n) (30 * 6), sum_range_list]

def dv (t : ℕ) : ℕ := [28, 26, 36, 26, 28, 36].getD (t % 6) 0
def b (n : ℕ) : ℕ := if n < 1 then [1].getD n 0 else dv (n - 1) * ((n - 1) / 6) + [6, 8, 18, 18, 22, 36].getD ((n - 1) % 6) 0
theorem b_step (n : ℕ) (hn : 1 ≤ n) : b (n + 6) = b n + dv (n - 1) := by
  rw [b, b, if_neg (show ¬ (n + 6 < 1) by omega), if_neg (show ¬ (n < 1) by omega),
    show n + 6 - 1 = n - 1 + 6 by omega, dv, dv, Nat.add_mod_right, Nat.add_div_right _ (by norm_num : 0 < 6)]
  ring
theorem grow_base : ∀ t : ℕ, t < 6 → (dv t : ℤ) = GsN (1 + (t : ℤ)) := by decide +kernel
theorem grow (n : ℕ) (hn : 1 ≤ n) : (dv (n - 1) : ℤ) = Gs n := by
  have h1 := grow_base ((n - 1) % 6) (Nat.mod_lt _ (by norm_num))
  have e1 : dv ((n - 1) % 6) = dv (n - 1) := by rw [dv, dv, Nat.mod_mod_of_dvd _ (by norm_num : 6 ∣ 6)]
  rw [e1, ← Gs_eq_GsN] at h1; rw [h1]
  have e : (((1 : ℤ) + (((n - 1) % 6 : ℕ) : ℤ)) + 6 * (((n - 1) / 6 : ℕ) : ℤ)) = n := by
    have := Nat.mod_add_div (n - 1) 6; omega
  rw [← e, Gs_periodic]

theorem period_ok : ∀ r : ℕ, r < 6 →
    ((List.range (30 * 6)).all fun c => decide (0 ≤ innerN c (1 + (r : ℤ)))) = true ∧
      STN (1 + (r : ℤ)) = b (1 + r) := by decide +kernel
theorem inner_nonneg (s : Fin 30) (i : Fin 6) (n : ℤ) (hn : 1 ≤ n) : 0 ≤ inner s i n := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 1 + t := ⟨(n - 1).toNat, by omega⟩
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ht : t < 6
    · rw [inner_eq, ← innerN_eq]; have hc : i.val + 6 * s.val < 30 * 6 := by have := i.isLt; have := s.isLt; omega
      exact of_decide_eq_true (List.all_eq_true.1 (period_ok t ht).1 _ (List.mem_range.2 hc))
    · have := ih (t - 6) (by omega) (by omega)
      have e : (1 : ℤ) + t = (1 + (t - 6 : ℕ)) + 6 := by push_cast [Nat.cast_sub (by omega : 6 ≤ t)]; ring
      rw [e, inner_shift]; have hpos := mhk_nonneg i; split_ifs <;> linarith
theorem cnt_eq_S (n : ℤ) (hn : 1 ≤ n) : (cnt n : ℤ) = S n := by
  rw [cnt_eq_sum, S, Nat.cast_sum]; refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [card_piece p.1 p.2 n hn]; exact Int.toNat_of_nonneg (inner_nonneg p.1 p.2 n hn)
theorem S_eq_b (n : ℕ) (hn : 1 ≤ n) : S n = b n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 7
    · obtain ⟨r, rfl⟩ : ∃ r, n = 1 + r := ⟨n - 1, by omega⟩
      rw [S_eq_ST, ST_eq_STN]; push_cast; exact (period_ok r (by omega)).2
    · have h1 := ih (n - 6) (by omega) (by omega)
      have h2 := S_shift ((n - 6 : ℕ) : ℤ)
      have h3 := b_step (n - 6) (by omega)
      have h4 := grow (n - 6) (by omega)
      rw [show n - 6 + 6 = n by omega] at h3
      rw [show ((n - 6 : ℕ) : ℤ) + 6 = n by omega] at h2
      rw [h2, h1, h3]; push_cast; linarith

theorem small_box (x y : ℤ) (s : Fin 30) (h : F (x, y, s) ≤ 0) :
    (-1) ≤ x ∧ x ≤ 1 ∧ (-1) ≤ y ∧ y ≤ 1 := by
  obtain ⟨b1, b2, b3, b4⟩ := coord_le x y s; omega
def smallL : List V := [(0, 0, 11)]
def smallOK : Bool :=
  (List.range 3).all fun a => (List.range 3).all fun b => (List.finRange 30).all fun s =>
    decide (0 < F ((a : ℤ) + (-1), (b : ℤ) + (-1), s)) ||
      decide (((a : ℤ) + (-1), (b : ℤ) + (-1), s) ∈ smallL)
theorem smallOK_eq : smallOK = true := by decide +kernel
theorem small_mem (v : V) (hF : F v ≤ 0) : v ∈ smallL := by
  obtain ⟨x, y, s⟩ := v; obtain ⟨hx1, hx2, hy1, hy2⟩ := small_box x y s hF
  have h := smallOK_eq; unfold smallOK at h
  simp only [List.all_eq_true, List.mem_range, List.mem_finRange, forall_const] at h
  have h' := h (x - (-1)).toNat (by omega) (y - (-1)).toNat (by omega) s
  have ex : (((x - (-1)).toNat : ℕ) : ℤ) + (-1) = x := by omega
  have ey : (((y - (-1)).toNat : ℕ) : ℤ) + (-1) = y := by omega
  rw [ex, ey] at h'; simp only [Bool.or_eq_true, decide_eq_true_eq] at h'
  rcases h' with h1 | h1
  · omega
  · exact h1
theorem cnt_small (n : ℤ) (hn : n ≤ 0) : cnt n = ((smallL.filter (fun v => decide (F v = n))).toFinset).card := by
  rw [cnt, ← Set.ncard_coe_finset]; congr 1; ext v
  simp only [Set.mem_ofPred_eq, List.coe_toFinset, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => ⟨small_mem v (by omega), h⟩, fun h => h.2⟩
theorem small_ok : ∀ n : ℕ, n < 1 → ((smallL.filter (fun v => decide (F v = (n : ℤ)))).toFinset).card = b n := by decide +kernel
theorem a_eq_cnt (n : ℕ) : a n = cnt n := by
  rw [a, cnt]; congr 1; ext v; simp only [Set.mem_ofPred_eq, dist_eq]; have := F_nonneg v; omega
theorem a_eq_S (n : ℕ) (hn : 1 ≤ n) : (a n : ℤ) = S n := by rw [a_eq_cnt]; exact cnt_eq_S n (by exact_mod_cast hn)
theorem a_eq_b (n : ℕ) : a n = b n := by
  rcases (show n < 1 ∨ 1 ≤ n by omega) with h | h
  · rw [a_eq_cnt, cnt_small _ (by omega)]; exact small_ok n h
  · have h1 := a_eq_S n h; rw [S_eq_b n h] at h1; exact_mod_cast h1

theorem drec_base : ∀ t : ℕ, t < 6 → (dv (t + 12) : ℤ) = 2 * (dv (t + 6) : ℤ) - (dv (t + 0) : ℤ) := by decide +kernel
theorem drec (t : ℕ) : (dv (t + 12) : ℤ) = 2 * (dv (t + 6) : ℤ) - (dv (t + 0) : ℤ) := by
  have e : ∀ o : ℕ, dv (t + o) = dv (t % 6 + o) := fun o => by rw [dv, dv, Nat.mod_add_mod]
  rw [e 0, e 6, e 12]
  exact drec_base (t % 6) (Nat.mod_lt _ (by norm_num))

theorem recur_base : ∀ q : ℕ, q < 6 → (b (q + 13) : ℤ) = 2 * (b (q + 7) : ℤ) - (b (q + 1) : ℤ) := by decide +kernel
theorem b_recur (q : ℕ) : (b (q + 13) : ℤ) = 2 * (b (q + 7) : ℤ) - (b (q + 1) : ℤ) := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rcases (show q < 6 ∨ 6 ≤ q by omega) with hq | hq
    · exact recur_base q hq
    · obtain ⟨u, rfl⟩ : ∃ u, q = u + 6 := ⟨q - 6, by omega⟩
      have h0 : (b ((u + 0) + 13) : ℤ) = 2 * (b ((u + 0) + 7) : ℤ) - (b ((u + 0) + 1) : ℤ) := ih (u + 0) (by omega)
      have st0 : b (u + 19) = b (u + 13) + dv (u + 12) := by
        have h := b_step (u + 13) (by omega)
        rw [show u + 13 + 6 = u + 19 by omega, show u + 13 - 1 = u + 12 by omega] at h
        exact h
      have st1 : b (u + 13) = b (u + 7) + dv (u + 6) := by
        have h := b_step (u + 7) (by omega)
        rw [show u + 7 + 6 = u + 13 by omega, show u + 7 - 1 = u + 6 by omega] at h
        exact h
      have st2 : b (u + 7) = b (u + 1) + dv (u + 0) := by
        have h := b_step (u + 1) (by omega)
        rw [show u + 1 + 6 = u + 7 by omega, show u + 1 - 1 = u + 0 by omega] at h
        exact h
      have hd := drec u
      rw [show (u + 0) + 13 = u + 13 by omega, show (u + 0) + 7 = u + 7 by omega, show (u + 0) + 1 = u + 1 by omega] at h0
      rw [show u + 6 + 13 = u + 19 by omega, show u + 6 + 7 = u + 13 by omega, show u + 6 + 1 = u + 7 by omega]
      omega

theorem recur : ∀ n : ℕ, 12 < n → (a n : ℤ) = 2 * a (n - 6) - a (n - 12) := by
  intro n hn
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 13 := ⟨n - 13, by omega⟩
  rw [show q + 13 - 6 = q + 7 by omega, show q + 13 - 12 = q + 1 by omega]
  simp only [a_eq_b]
  exact b_recur q

theorem bv0 : b 0 = 1 := by decide
theorem bv1 : b 1 = 6 := by decide
theorem bv2 : b 2 = 8 := by decide
theorem bv3 : b 3 = 18 := by decide
theorem bv4 : b 4 = 18 := by decide
theorem bv5 : b 5 = 22 := by decide
theorem bv6 : b 6 = 36 := by decide
theorem bv7 : b 7 = 34 := by decide
theorem bv8 : b 8 = 34 := by decide
theorem bv9 : b 9 = 54 := by decide
theorem bv10 : b 10 = 44 := by decide
theorem bv11 : b 11 = 50 := by decide
theorem bv12 : b 12 = 72 := by decide

open PowerSeries in
theorem gf : PowerSeries.mk (fun n => (a n : ℚ)) * (X ^ 12 - 2 * X ^ 6 + 1) =
      X ^ 12 + 6 * X ^ 11 + 8 * X ^ 10 + 18 * X ^ 9 + 18 * X ^ 8 + 22 * X ^ 7 + 34 * X ^ 6 + 22 * X ^ 5 + 18 * X ^ 4 + 18 * X ^ 3 + 8 * X ^ 2 + 6 * X + 1 := by
  set A : ℚ⟦X⟧ := PowerSeries.mk (fun n => (a n : ℚ)) with hA
  have e1 : A * (X ^ 12 - 2 * X ^ 6 + 1) = C 1 * A - C 2 * (A * X ^ 6) + C 1 * (A * X ^ 12) := by simp only [map_ofNat, map_one, map_neg]; ring
  have e2 : (X ^ 12 + 6 * X ^ 11 + 8 * X ^ 10 + 18 * X ^ 9 + 18 * X ^ 8 + 22 * X ^ 7 + 34 * X ^ 6 + 22 * X ^ 5 + 18 * X ^ 4 + 18 * X ^ 3 + 8 * X ^ 2 + 6 * X + 1 : ℚ⟦X⟧) = C 1 + X ^ 1 * C 6 + X ^ 2 * C 8 + X ^ 3 * C 18 + X ^ 4 * C 18 + X ^ 5 * C 22 + X ^ 6 * C 34 + X ^ 7 * C 22 + X ^ 8 * C 18 + X ^ 9 * C 18 + X ^ 10 * C 8 + X ^ 11 * C 6 + X ^ 12 * C 1 := by simp only [map_ofNat, map_one, map_neg]; ring
  rw [e1, e2]; ext n
  have hc : ∀ k, coeff k A = (b k : ℚ) := fun k => by rw [hA, coeff_mk, a_eq_b]
  simp only [map_add, map_sub, map_neg, coeff_C_mul, coeff_mul_C, coeff_X_pow, coeff_mul_X_pow', coeff_C, hc]
  rcases Nat.lt_or_ge n 13 with hn | hn
  · interval_cases n <;> norm_num [bv0, bv1, bv2, bv3, bv4, bv5, bv6, bv7, bv8, bv9, bv10, bv11, bv12]
  · obtain ⟨q, rfl⟩ : ∃ q, n = q + 13 := ⟨n - 13, by omega⟩
    have h : (b ((q + 0) + 13) : ℤ) = 2 * (b ((q + 0) + 7) : ℤ) - (b ((q + 0) + 1) : ℤ) := b_recur (q + 0)
    rw [show (q + 0) + 13 = q + 13 by omega, show (q + 0) + 7 = q + 7 by omega, show (q + 0) + 1 = q + 1 by omega] at h
    have hq := congrArg (fun z : ℤ => (z : ℚ)) h
    push_cast at hq
    simp only [show q + 13 - 6 = q + 7 by omega, show 6 ≤ q + 13 by omega, show q + 13 - 12 = q + 1 by omega, show 12 ≤ q + 13 by omega, show ¬ q + 13 = 0 by omega, show ¬ q + 13 = 1 by omega, show ¬ q + 13 = 2 by omega, show ¬ q + 13 = 3 by omega, show ¬ q + 13 = 4 by omega, show ¬ q + 13 = 5 by omega, show ¬ q + 13 = 6 by omega, show ¬ q + 13 = 7 by omega, show ¬ q + 13 = 8 by omega, show ¬ q + 13 = 9 by omega, show ¬ q + 13 = 10 by omega, show ¬ q + 13 = 11 by omega, show ¬ q + 13 = 12 by omega, if_true, if_false]
    linear_combination (1) * hq

end Count

open PowerSeries in
theorem conjecture :
    PowerSeries.mk (fun n => (a n : ℚ)) * (X ^ 12 - 2 * X ^ 6 + 1) =
          X ^ 12 + 6 * X ^ 11 + 8 * X ^ 10 + 18 * X ^ 9 + 18 * X ^ 8 + 22 * X ^ 7 + 34 * X ^ 6 + 22 * X ^ 5 + 18 * X ^ 4 + 18 * X ^ 3 + 8 * X ^ 2 + 6 * X + 1 ∧
        ∀ n : ℕ, 12 < n → (a n : ℤ) = 2 * a (n - 6) - a (n - 12) :=
  ⟨Count.gf, Count.recur⟩

end OMA.S_oeis_a315942

theorem OMA.solution : type_of% @OMA.S_oeis_a315942.main :=
  OMA.S_oeis_a315942.conjecture
