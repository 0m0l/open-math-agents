import OMAStatements.S_oeis_a315575

namespace OMA.S_oeis_a315575






/-- The vertex of class s in the cell (x, y) of the translation lattice is (x, y, s). -/
abbrev V := ℤ × ℤ × Fin 25

/-- Field k of the B-bit fields packed in the natural number T. -/
def tgetN (T B k : ℕ) : ℕ := T >>> (B * k) % 2 ^ B

/-- Field k of the B-bit fields packed in the natural number T, each stored as value + off. -/
def tget (T B off k : ℕ) : ℤ := (tgetN T B k : ℤ) - (off : ℤ)

def CcT (s : ℕ) : ℕ :=
  match s with
  | 0 => 631047603165383250
  | 1 => 487009593638498700
  | 2 => 524198339956651437
  | 3 => 559064917719103950
  | 4 => 521873936944217550
  | 5 => 526561363314974988
  | 6 => 631083922482546225
  | 7 => 488171811787713900
  | 8 => 525360558105866637
  | 9 => 561388220146169262
  | 10 => 596254797908621775
  | 11 => 559028598401940975
  | 12 => 562587891483912525
  | 13 => 525399145165759788
  | 14 => 670600473427228113
  | 15 => 635733895664775600
  | 16 => 632246140631761425
  | 17 => 635770214981938575
  | 18 => 562551572166749550
  | 19 => 669437121406647825
  | 20 => 633409459366345200
  | 21 => 598579234207052175
  | 22 => 596218478591458800
  | 23 => 599742552941635950
  | 24 => 595056260442243600
  | _ => 0

/-- The potential of facet i is Ac i * x + Bc i * y + Cc s i at (x, y, s) (packed tables, which
the kernel reads in constant time). -/
def Ac (i : Fin 12) : ℤ := tget 413827270140472650 5 16 i.val

def Bc (i : Fin 12) : ℤ := tget 636932433131153775 5 16 i.val

def Cc (s : Fin 25) (i : Fin 12) : ℤ := tget (CcT s.val) 5 16 i.val

/-- The same tables in natural numbers, for the kernel checks: each value is stored as value + 16. -/
def AcN (i : ℕ) : ℕ := tgetN 413827270140472650 5 i

def BcN (i : ℕ) : ℕ := tgetN 636932433131153775 5 i

def CcN (s i : ℕ) : ℕ := tgetN (CcT s) 5 i

theorem Ac_eq (i : Fin 12) : Ac i = (AcN i.val : ℤ) - 16 := rfl

theorem Bc_eq (i : Fin 12) : Bc i = (BcN i.val : ℤ) - 16 := rfl

theorem Cc_eq (s : Fin 25) (i : Fin 12) : Cc s i = (CcN s.val i.val : ℤ) - 16 := rfl


/-- The potential of facet i at v (facets in angular order around the growth polygon). -/
def pot (v : V) (i : Fin 12) : ℤ := Ac i * v.1 + Bc i * v.2.1 + Cc v.2.2 i

/-- The largest facet potential at v. -/
def F (v : V) : ℤ := max (max (max (max (max (max (max (max (max (max (max (pot v 0) (pot v 1)) (pot v 2)) (pot v 3)) (pot v 4)) (pot v 5)) (pot v 6)) (pot v 7)) (pot v 8)) (pot v 9)) (pot v 10)) (pot v 11)

theorem le_F0 (v : V) : pot v 0 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_refl _)))))))))))
theorem le_F1 (v : V) : pot v 1 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))))))))
theorem le_F2 (v : V) : pot v 2 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))))))))
theorem le_F3 (v : V) : pot v 3 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))))))
theorem le_F4 (v : V) : pot v 4 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))))))
theorem le_F5 (v : V) : pot v 5 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))))
theorem le_F6 (v : V) : pot v 6 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))))
theorem le_F7 (v : V) : pot v 7 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))
theorem le_F8 (v : V) : pot v 8 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))
theorem le_F9 (v : V) : pot v 9 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
theorem le_F10 (v : V) : pot v 10 ≤ F v := le_max_of_le_left (le_max_right _ _)
theorem le_F11 (v : V) : pot v 11 ≤ F v := le_max_right _ _

theorem le_F (v : V) (i : Fin 12) : pot v i ≤ F v := by
  fin_cases i
  exacts [le_F0 v, le_F1 v, le_F2 v, le_F3 v, le_F4 v, le_F5 v, le_F6 v, le_F7 v, le_F8 v, le_F9 v, le_F10 v, le_F11 v]

theorem F_le (v : V) (t : ℤ) (h0 : pot v 0 ≤ t) (h1 : pot v 1 ≤ t) (h2 : pot v 2 ≤ t) (h3 : pot v 3 ≤ t) (h4 : pot v 4 ≤ t) (h5 : pot v 5 ≤ t) (h6 : pot v 6 ≤ t) (h7 : pot v 7 ≤ t) (h8 : pot v 8 ≤ t) (h9 : pot v 9 ≤ t) (h10 : pot v 10 ≤ t) (h11 : pot v 11 ≤ t) : F v ≤ t :=
  max_le (max_le (max_le (max_le (max_le (max_le (max_le (max_le (max_le (max_le (max_le (h0) h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11

theorem F_le_all (v : V) (t : ℤ) (h : ∀ i, pot v i ≤ t) : F v ≤ t :=
  F_le v t (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7) (h 8) (h 9) (h 10) (h 11)

theorem max_ex {v : V} {a b : ℤ} (ha : ∃ i, a = pot v i) (hb : ∃ i, b = pot v i) :
    ∃ i, max a b = pot v i := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem exists_F (v : V) : ∃ i, F v = pot v i :=
  max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (⟨0, rfl⟩) ⟨1, rfl⟩) ⟨2, rfl⟩) ⟨3, rfl⟩) ⟨4, rfl⟩) ⟨5, rfl⟩) ⟨6, rfl⟩) ⟨7, rfl⟩) ⟨8, rfl⟩) ⟨9, rfl⟩) ⟨10, rfl⟩) ⟨11, rfl⟩

/-- A statement about every vertex class follows from the statements about each class. -/
theorem cls (P : Fin 25 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11) (h12 : P 12) (h13 : P 13) (h14 : P 14) (h15 : P 15) (h16 : P 16) (h17 : P 17) (h18 : P 18) (h19 : P 19) (h20 : P 20) (h21 : P 21) (h22 : P 22) (h23 : P 23) (h24 : P 24) : ∀ s, P s := by
  intro s
  fin_cases s
  exacts [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24]

/-- The change of the potential of facet j along the edge e. -/
def dl (e : Fin 25 × Fin 25 × ℤ × ℤ) (j : Fin 12) : ℤ := Ac j * e.2.2.1 + Bc j * e.2.2.2 + Cc e.2.1 j - Cc e.1 j

theorem E_step : ∀ e ∈ E, ∀ j : Fin 12, dl e j ≤ 1 ∧ -dl e j ≤ 1 := by
  decide +kernel

theorem E_move : ∀ e ∈ E, e.2.2.1 ≠ 0 ∨ e.2.2.2 ≠ 0 ∨ e.1 ≠ e.2.1 := by
  decide +kernel

theorem adj_of_mem (e : Fin 25 × Fin 25 × ℤ × ℤ) (he : e ∈ E) (x y : ℤ) :
    G.Adj (x, y, e.1) (x + e.2.2.1, y + e.2.2.2, e.2.1) := by
  rw [G, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl ⟨e, he, rfl, rfl, rfl, rfl⟩⟩
  intro h
  simp only [Prod.mk.injEq] at h
  rcases E_move e he with h' | h' | h' <;> omega

/-- Along an edge e the potential of facet j changes by dl e j. -/
theorem shift (x y : ℤ) (e : Fin 25 × Fin 25 × ℤ × ℤ) (j : Fin 12) :
    pot (x + e.2.2.1, y + e.2.2.2, e.2.1) j = pot (x, y, e.1) j + dl e j := by
  simp only [pot, dl]
  ring

theorem lip (u w : V) (h : G.Adj u w) : F w ≤ F u + 1 := by
  rw [G, SimpleGraph.fromRel_adj] at h
  obtain ⟨-, h | h⟩ := h
  · obtain ⟨e, he, h1, h2, h3, h4⟩ := h
    obtain ⟨x, y, s⟩ := u
    obtain ⟨x', y', s'⟩ := w
    simp only at h1 h2 h3 h4
    subst h1 h2 h3 h4
    apply F_le_all
    intro j
    have hs := (E_step e he j).1
    have hu := le_F (x, y, e.1) j
    rw [shift x y e j]
    omega
  · obtain ⟨e, he, h1, h2, h3, h4⟩ := h
    obtain ⟨x, y, s⟩ := w
    obtain ⟨x', y', s'⟩ := u
    simp only at h1 h2 h3 h4
    subst h1 h2 h3 h4
    apply F_le_all
    intro j
    have hs := (E_step e he j).2
    have hu := le_F (x + e.2.2.1, y + e.2.2.2, e.2.1) j
    rw [shift x y e j] at hu
    omega

theorem step_down (v w : V) (hadj : G.Adj v w) (h : ∀ j, pot w j ≤ F v - 1) : F w + 1 = F v := by
  have hw := F_le_all w (F v - 1) h
  have hl := lip w v hadj.symm
  omega

theorem pair_of {a f b : ℤ} (hl : a ≤ f) (hf : f = b) : a ≤ b + 0 := by omega

theorem bound_of {r f b : ℤ} (hr : r < f) (hf : f = b) : r + 1 ≤ b := by omega

theorem not_pair2 {a b : ℤ} (h : ¬ a ≤ b + (-2)) : b ≤ a + 1 := by omega

/-- Three facts pot a_k ≤ pot b_k + t_k and a bound r ≤ pot i0 at (x, y, s), with multipliers
whose x and y parts cancel and whose constants add up to a positive number, cannot hold together. -/
theorem farkas (x y : ℤ) (s : Fin 25) (a1 b1 a2 b2 a3 b3 i0 : Fin 12) (t1 t2 t3 r l1 l2 l3 l0 : ℤ)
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
  have hx' : (l1 * (Ac a1 - Ac b1) + l2 * (Ac a2 - Ac b2) + l3 * (Ac a3 - Ac b3) - l0 * Ac i0) * x = 0 := by
    rw [hx, zero_mul]
  have hy' : (l1 * (Bc a1 - Bc b1) + l2 * (Bc a2 - Bc b2) + l3 * (Bc a3 - Bc b3) - l0 * Bc i0) * y = 0 := by
    rw [hy, zero_mul]
  simp only [pot] at e1 e2 e3 e0
  nlinarith [e1, e2, e3, e0, hx', hy', hk]

/-- Certificates of the far facts, the same for every class: for maximal facet i and a facet j not
adjacent to i, the fields k1, k2, m1, m2, m0, mj of entry i * 12 + j give the facts pot k1 ≤ pot i,
pot k2 ≤ pot i, 11 ≤ pot i and pot i ≤ pot j + 1 with multipliers m1, m2, m0, mj. -/
def fdN (i j f : ℕ) : ℕ := tgetN 275740623638429011660930212358932295476629420025364344699885564951283038370289584811779287306824429513297696496051916885299431080172969706309328095845702649566132956787192805937524433208867703944191558692195870605392278885689853587046939349225096672990592486992417928605770610064405619773436197069917139279734770838496479729152464293993840617837849299223009119624715429227853315497361351782984948881267279947100132473446451866586734557383326226962813515028642741781834469355187236590881742200405624258348985355718996485671242056188579054231099642546532087020104243394530751430454118550843848788515714670824051558063846639032851498389871243792610847383860898334698252652954381392546757511531177505618268249549637245018853349090562019686656433891885123703313701748334290512436647224878970584370319869441959437510304632831256124674901027841574498581234442386393200039867979682566144542518469460394507592695080273681190410132074659479841355099786956696500847721129408023212985753643955400210642287463024855565569684689427393473022395213440101106230679039573777134634069588041044745352257451755292472016237361242381667226659957334312847182359718933147975987213289085967771980729442006461651784386932790533608279152166343723144052203641027532831089983324058070713794141502803579992558878243771789374878699428776901141096377324408848354928599512152504032622231766441581624426674964311855349759790870888124833284122905587495066114842652109464425233013735118679855631862427273197483112487180829057976621072632871496901790124149763335125716814528512 6 ((i * 12 + j) * 6 + f)

def fd (i j : Fin 12) (f : ℕ) : ℤ := (fdN i.val j.val f : ℤ)

def fk1 (i j : Fin 12) : Fin 12 := ⟨fdN i.val j.val 0 % 12, Nat.mod_lt _ (by norm_num)⟩

def fk2 (i j : Fin 12) : Fin 12 := ⟨fdN i.val j.val 1 % 12, Nat.mod_lt _ (by norm_num)⟩

def fm1 (i j : Fin 12) : ℤ := fd i j 2

def fm2 (i j : Fin 12) : ℤ := fd i j 3

def fm0 (i j : Fin 12) : ℤ := fd i j 4

def fmj (i j : Fin 12) : ℤ := fd i j 5

/-- The edges of E by position p, in natural numbers: source and target class, dx + 1, dy + 1, and
the potential changes dl + 8 at entry p * 12 + j. -/
def srcv (p : ℕ) : ℕ := tgetN 2786424027479916724760668822110688390492107114557481023785930047862544430722983145292563299698679660117333177041028325190569607143721456792549608474731293745086464 5 p

def dstv (p : ℕ) : ℕ := tgetN 2666123858624358950919654265613847062969947631082910107256794977944132833068067131870500978873244659801143782523576703686515092658898198425629543648633491173120161 5 p

def dxv (p : ℕ) : ℕ := tgetN 35104097222852388258464467461581314550089094513710651607736477264 2 p

def dyv (p : ℕ) : ℕ := tgetN 7136972608975870358596245882882151327159036885234713336718120209 2 p

def dlvN (p j : ℕ) : ℕ := tgetN 1616290829820246367560821274298829495903522861067433802797865295359805910584995584397790005181475927759547397470808113983503174353945259560413011082401747672308919597957092398614330642545727091106884333794412687644368800208435547509671816701407657118970409734998272491018212609099041710533253399597916858511239535369067583446439407124136862056820774734107160254712617342785375151348226621847093182875030485638800357935929652198813843434746897844676161172689493827582778135046004253772327082124433848956034460071071819287684186974916660345866219325095642688156738647496494541320573189537369968408781222838882996074206452720366683483792150481575010466201356745903327597532617216775194163187574115760825136815709941065091620202679304000674711300303243438606407212987049113681106276081725497368344791923397289060860864963601023289215839889952976017952814662006943324636910561764227282741411831086828764104473910903457282708572341650852331413875825204438157906939730510058791337998040592679712651859206788676442258127355041343890261301481175247763897397936033029989995981569393758166527340918987007392705887778194315511198302991549411065558994256173205940118253105241522846130854610890190906625122092596174935904468653957482947684383892257227956014779004692068174935538628512001617065529726037960124071877069047222863944618127963104162916785720166691092584735586445057395513932358090658059849698730009005147039456346980054699410489475524758550995220278601987403496134662736352730526454860218386454284838189863225624705347256366680087361735585258758566196949907109768 4 (p * 12 + j)

def dlv (p : ℕ) (j : Fin 12) : ℤ := (dlvN p j.val : ℤ) - 8

theorem dlv_neg (p : ℕ) (j : Fin 12) (h : dlvN p j.val + 1 ≤ 8) : dlv p j ≤ -1 := by
  unfold dlv
  omega

theorem dlv_le (p : ℕ) (j : Fin 12) (c : ℕ) (h : dlvN p j.val + 1 ≤ c + 8) : dlv p j ≤ (c : ℤ) - 1 := by
  unfold dlv
  omega

/-- The next and the previous facet around the growth polygon. -/
def nxt (i : Fin 12) : Fin 12 := ⟨(i.val + 1) % 12, Nat.mod_lt _ (by norm_num)⟩

def prv (i : Fin 12) : Fin 12 := ⟨(i.val + 11) % 12, Nat.mod_lt _ (by norm_num)⟩

/-- The facets i and j are not equal and not adjacent sides of the growth polygon. -/
def nonadj (i j : Fin 12) : Prop := j ≠ i ∧ j ≠ nxt i ∧ j ≠ prv i

instance : DecidableRel nonadj := fun i j => by unfold nonadj; infer_instance

/-- The x and y parts of the far certificate of (i, j) cancel, in natural numbers (Ac = AcN - 16). -/
def farXYN (i j : ℕ) : Bool :=
  (fdN i j 2 * AcN (fdN i j 0 % 12) + fdN i j 3 * AcN (fdN i j 1 % 12) + fdN i j 5 * AcN i + fdN i j 4 * 16 ==
      (fdN i j 2 + fdN i j 3 + fdN i j 4) * AcN i + fdN i j 5 * AcN j) &&
    (fdN i j 2 * BcN (fdN i j 0 % 12) + fdN i j 3 * BcN (fdN i j 1 % 12) + fdN i j 5 * BcN i + fdN i j 4 * 16 ==
      (fdN i j 2 + fdN i j 3 + fdN i j 4) * BcN i + fdN i j 5 * BcN j)

/-- The constants of the far certificate of (i, j) at class s add up to a positive number. -/
def farCN (s i j : ℕ) : Bool :=
  Nat.blt ((fdN i j 2 + fdN i j 3 + fdN i j 4) * CcN s i + fdN i j 5 * (CcN s j + 1))
    (fdN i j 2 * CcN s (fdN i j 0 % 12) + fdN i j 3 * CcN s (fdN i j 1 % 12) + fdN i j 5 * CcN s i +
      fdN i j 4 * 27)

/-- j is i or a neighbor of i around the growth polygon. -/
def nearB (i j : ℕ) : Bool := j == i || j == (i + 1) % 12 || j == (i + 11) % 12

def farOK : Bool := (List.range 12).all fun i => (List.range 12).all fun j => nearB i j || farXYN i j

def farCOK : Bool :=
  (List.range 25).all fun s => (List.range 12).all fun i => (List.range 12).all fun j => nearB i j || farCN s i j

/-- The edge tables agree with E; dl in natural numbers, moved across (Ac = AcN - 16, dx = dxv - 1). -/
def dlOK : Bool :=
  (List.range 108).all fun p =>
    decide ((E.getD p (0, 0, 0, 0)).1.val = srcv p ∧ (E.getD p (0, 0, 0, 0)).2.1.val = dstv p ∧
      (E.getD p (0, 0, 0, 0)).2.2.1 + 1 = (dxv p : ℤ) ∧ (E.getD p (0, 0, 0, 0)).2.2.2 + 1 = (dyv p : ℤ)) &&
    (List.range 12).all fun j =>
      dlvN p j + 1 * AcN j + 16 * dxv p + 1 * BcN j + 16 * dyv p + CcN (srcv p) j ==
        AcN j * dxv p + BcN j * dyv p + 32 + CcN (dstv p) j + 8

/-- The far certificate of (i, j) at class s, in the integers. -/
def farCert (s : Fin 25) (i j : Fin 12) : Prop :=
  0 ≤ fm1 i j ∧ 0 ≤ fm2 i j ∧ 0 ≤ fmj i j ∧ 0 ≤ fm0 i j ∧
    fm1 i j * (Ac (fk1 i j) - Ac i) + fm2 i j * (Ac (fk2 i j) - Ac i) + fmj i j * (Ac i - Ac j) - fm0 i j * Ac i = 0 ∧
    fm1 i j * (Bc (fk1 i j) - Bc i) + fm2 i j * (Bc (fk2 i j) - Bc i) + fmj i j * (Bc i - Bc j) - fm0 i j * Bc i = 0 ∧
    0 < fm1 i j * (Cc s (fk1 i j) - Cc s i - 0) + fm2 i j * (Cc s (fk2 i j) - Cc s i - 0) +
      fmj i j * (Cc s i - Cc s j - 1) + fm0 i j * (11 - Cc s i)

/-- Beyond F = 10, a facet that is not adjacent to a maximal facet i has slack at least 2. -/
theorem far (s : Fin 25) (i j : Fin 12) (hc : farCert s i j) (x y : ℤ)
    (h : F (x, y, s) = pot (x, y, s) i) (hF : 10 < F (x, y, s)) :
    pot (x, y, s) j ≤ pot (x, y, s) i + (-2) := by
  by_contra hc'
  exact farkas x y s (fk1 i j) i (fk2 i j) i i j i 0 0 1 11 (fm1 i j) (fm2 i j) (fmj i j) (fm0 i j) hc
    (pair_of (le_F _ _) h) (pair_of (le_F _ _) h) (not_pair2 hc') (bound_of hF h)

/-- The slack class of a slack d ≥ 0: 2 when d ≥ 2, else d. -/
def scl (d : ℤ) : Fin 3 := if 2 ≤ d then 2 else if d = 1 then 1 else 0

theorem scl_le (d : ℤ) (hd : 0 ≤ d) : ((scl d).val : ℤ) ≤ d := by
  have e2 : ((2 : Fin 3).val : ℤ) = 2 := rfl
  have e1 : ((1 : Fin 3).val : ℤ) = 1 := rfl
  have e0 : ((0 : Fin 3).val : ℤ) = 0 := rfl
  unfold scl
  split_ifs <;> omega

theorem scl_eq (d : ℤ) (hd : 0 ≤ d) (h1 : (scl d).val ≤ 1) : d = (scl d).val := by
  have e2 : (2 : Fin 3).val = 2 := rfl
  have e1 : (1 : Fin 3).val = 1 := rfl
  have e0 : (0 : Fin 3).val = 0 := rfl
  unfold scl at *
  split_ifs at * <;> omega

/-- Descent rules beyond F = 10, for class s, maximal facet i and the slack classes c1, c2 of the
next and the previous facet: kind 0 names an edge by its position in E; kind 1 is a corner point
within F ≤ 10 (multipliers mu1, mu2, mu0); kinds 2 and 3 are a line of the next or the previous
facet without lattice points (modulus g). -/
def ruleT : ℕ := 23996542913024864578805775469270526643795464800106012972670980670514224427809142006995020549869480608771063515261376316287733146522985279949538430936821898436239031395506319644752843117100197457785042654812664226323057609781689064935517041959920148130465553972651192476417846855975337976273751695558498011471140695915803305663535498828741159407515972461353469981649249262183436410822116119824528722222413119042441098546703026342823723407792832414735422661516184542671744888112202733077876520905843241785056370807873135156936573588410354787171848022187717530016415183762178446844099480113348968798698545345953535720180449947230138381199056543613886775372423389192183301245275373111127818818357383365912852626426032056039111815745169971830261196342836083512251948988292874492795902996027383054400614125203448609405776096598007874034043258053605628314698815054921215690979855294961188089790521303062693800970357207054039026702887412575707273770977006805572271275023115784624496910400623303858378324983072246001733305051504110725146028645336339881695468259349606847545554661371174401829666977304283006929312956512627869570219551969706077745642926374984985378809084149902542428638107675406517138530813944076796534181367924633326495424856397832561167658063366387642884452008102929502547748685858990767052123219645344377335571858636364609898725433509150942286080366280636683949613506010876483256288781079072473825063984480590154159655007059111071578167695518413810045082343057440041713545212713882592578567419324292090348450256129993606136560591813828175199750794567214724836675719378833968129447921520182296991079363673306658175696130647087430814765331580226320137299195536070907574259662720820681997773897694263563706094270873718034511323627111294699924432983630323855312682524775609216535794071964550397070549776103363215248810016087777244233838193877261271582201871637589219993161383812370727310550723217421554924228229484964485514720465253320349184336452900321034554657670383825408695749075100875626091104006916303929787080875444413706957328156421871202689362064645697832365960732501293143350426874346013858500114461452490375515906162405979781506691678077597483501414678077609299894748374375162929113018490271656133732136624544268399735708414195384350184993972195660011980742449193742828773420336981802899105195944139985483828921469400385984714991321192160345281553297732933763945944370205372195017172816856248216597726985031551413241018694319074811102268317016236840892811167929051472594144837946182913067867249968357384979730948111067436327084377845380154934468971870098841898175790063745448598553140061547543397391723871155205813879670668388597260978228953631040725354563848499437665180408170284307733036526563566473829494677473035793773287061291407001835227176977635712278751282895191698240668886152521584857468937453768571029841987946170270199320873114075185819295776709002597071808737857571289562983618064339678308269736656981965854358447371474680343098617098738404134578079483373786422148362198541974676853428843125654885981227661818158437501465824611876725200574472962167551579186665638047888895508320469314194568522281549694567099136312130260369093052891028826838193889509540412725268022548836548238582641533552515998802003104158055634611172449488516578549654055223561386237455575762793048379701828527501791441224636173050566263961504037955781921848439304320428900951534734935382492910071010170815105164611801907879221495320150644428745672825884204503612485540942616374511886864245642558841433561175130563846179311581650877439231256226348882096533383649087488325712464280779272879146539907139849111236538069516449923613923136091513906149271577538006980273247401594526999365577048497203589204780880067089196045228863405211343736777747869307886541341225432691576593347940833793904528825008788422020407725953066925962288822483535547338899265155982359685794288986348449547090815907150071779102046289521976947011722138183493756105909671068806329083531842073749945823471899633116220865218258180684104560643217607880340021190135399405232853637533356239985870005079342037216001092030163014753200960127386696046357688355594418210600162641413335445684394122035634722521578418652870867399495702321309437894614670777394542662683110400965553339260168823584233441238580648090214240623865083370791783168969956506459286646890260010834724852559359282922335308260781420245773715672313046678995626306287837417388203548108791133144951092850695872831314300514351860380919404238414115980439974230067363320128035511763651177325663174031503625866083871150250592283858197767925822322984045666486000891447513648010988624768416440604971230342561123159055383950471581644537621717210836517665677373775971544028736433020583246418853412877026221923118099660278750120235751030397225308872666821420271709617968219641877446659949667798737674380171204069256571540555708021461587188176317147714236481210696197908778248410022907204026244114546717873916190077831796525470551736664999328632603137579312746219906841736698507182470030005516884818095103243009967133411907826453681393163690564925958886724286703617010390221459246011742152852411832628456626978552914699249565573888559003353502689678763488731342986047190279601071996748870307886845936547573766438177481215292579408329507237113504039491804012978152526223393893156476407721634344027133111722784469658278025572689389202325344838657082370062478079745109581021183607413123018123649432544505169157804514229661020527732210305789038527117501512146132692252631135957894797319448308615614290615030632089418441623186448686411261496124953041347125072508239828046761205428068697972765591890772637012316228810668368618309460014407716905177771770124156329488991312833167802862
def ruleV : ℕ := 38774011145713054797285590193677751621906454920114886880663595057656389376123536888989896285753675849159873269503298190571225178487156364433590111816165762549163036364491112262935361448480106194034405287602581683945660202891169879343221451801801665954906477121370037663915939688691020843284110881580087144190759254218669002104076823902841801445350831041773603512757419390601997616404505778533311318399350853297213391730801964378408416132530989908730689324222580466625819978529826129902787274309996159252330789255813672611464302414075638106221059496782654618522117377607513630053116801089634226717506337520304708945595672166058533231516060246395176112588441759442003790691185893773887438633579026862201917111545294490448019684305263000932475608265149748064970544602495369848197679739214327222605164424386687479117522831652560941674810068814791189027166064681691514690187851013104757855588529739715861392286265747744379931873772020343989577473746794729722569851171711174971462422457586820616080161110832654314960136230379132766512687403860307054178728071926251247861540098402813040782326719021006684145209235617803209950864950412530952691532857761479133248922560888533003523945222160979528748064580670768214029701372819831294395848373933333919381566830347340182401372721356183503177216152616300283668876567685897933994226312724735062987255029917197372068986661916162793576040361473361493732251000018087636189143755275833435431561529296420875296970012113533453915568265270667654101216906144394060393168553376037274073531345714297672008529550911942278976896144880914649282590233308889647066365603824248291328
def ruleW (s k : ℕ) : ℕ := ruleV >>> (48 * (ruleT >>> (7 * (s * 108 + k)) % 2 ^ 7)) % 2 ^ 48

def rd (s : Fin 25) (i : Fin 12) (c1 c2 : Fin 3) (f : ℕ) : ℤ :=
  tget (ruleW s.val (((i.val * 3 + c1.val) * 3 + c2.val))) 8 128 f

def rk (s : Fin 25) (i : Fin 12) (c1 c2 : Fin 3) : ℕ := (rd s i c1 c2 0).toNat

def re (s : Fin 25) (i : Fin 12) (c1 c2 : Fin 3) : ℕ := (rd s i c1 c2 1).toNat

def r1 (s : Fin 25) (i : Fin 12) (c1 c2 : Fin 3) : ℤ := rd s i c1 c2 2

def r2 (s : Fin 25) (i : Fin 12) (c1 c2 : Fin 3) : ℤ := rd s i c1 c2 3

def r0 (s : Fin 25) (i : Fin 12) (c1 c2 : Fin 3) : ℤ := rd s i c1 c2 4

def rg (s : Fin 25) (i : Fin 12) (c1 c2 : Fin 3) : ℤ := rd s i c1 c2 5

def ruleOK (s : Fin 25) (i : Fin 12) (c1 c2 : Fin 3) : Bool :=
  if rk s i c1 c2 = 0 then
    decide (re s i c1 c2 < 108 ∧ srcv (re s i c1 c2) = s.val ∧ dlvN (re s i c1 c2) i.val + 1 ≤ 8 ∧
      dlvN (re s i c1 c2) (nxt i).val + 1 ≤ c1.val + 8 ∧ dlvN (re s i c1 c2) (prv i).val + 1 ≤ c2.val + 8)
  else if rk s i c1 c2 = 1 then
    decide (c1.val ≤ 1 ∧ c2.val ≤ 1 ∧ 0 < r0 s i c1 c2 ∧
      r1 s i c1 c2 * (Ac i - Ac (nxt i)) + r2 s i c1 c2 * (Ac i - Ac (prv i)) = r0 s i c1 c2 * Ac i ∧
      r1 s i c1 c2 * (Bc i - Bc (nxt i)) + r2 s i c1 c2 * (Bc i - Bc (prv i)) = r0 s i c1 c2 * Bc i ∧
      r1 s i c1 c2 * ((c1.val : ℤ) - (Cc s i - Cc s (nxt i))) +
        r2 s i c1 c2 * ((c2.val : ℤ) - (Cc s i - Cc s (prv i))) + r0 s i c1 c2 * Cc s i ≤ r0 s i c1 c2 * 10)
  else if rk s i c1 c2 = 2 then
    decide (c1.val ≤ 1 ∧ rg s i c1 c2 ∣ Ac i - Ac (nxt i) ∧ rg s i c1 c2 ∣ Bc i - Bc (nxt i) ∧
      ¬ rg s i c1 c2 ∣ (c1.val : ℤ) - (Cc s i - Cc s (nxt i)))
  else if rk s i c1 c2 = 3 then
    decide (c2.val ≤ 1 ∧ rg s i c1 c2 ∣ Ac i - Ac (prv i) ∧ rg s i c1 c2 ∣ Bc i - Bc (prv i) ∧
      ¬ rg s i c1 c2 ∣ (c2.val : ℤ) - (Cc s i - Cc s (prv i)))
  else false

/-- All the tables: the far certificates for non-adjacent facets, the edge tables and the descent
rules. -/
theorem tables_ok : farOK = true ∧ farCOK = true ∧ dlOK = true ∧ (∀ s i c1 c2, ruleOK s i c1 c2 = true) := by
  decide +kernel

/-- The far certificates hold in the integers: the natural-number checks moved across. -/
theorem far_cert (s : Fin 25) (i j : Fin 12) (hij : nonadj i j) : farCert s i j := by
  have hn : nearB i.val j.val = false := by
    obtain ⟨h1, h2, h3⟩ := hij
    have e1 : j.val ≠ i.val := fun h => h1 (Fin.ext h)
    have e2 : j.val ≠ (i.val + 1) % 12 := fun h => h2 (Fin.ext h)
    have e3 : j.val ≠ (i.val + 11) % 12 := fun h => h3 (Fin.ext h)
    simp only [nearB, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨⟨e1, e2⟩, e3⟩
  have hxy := tables_ok.1
  have hc := tables_ok.2.1
  unfold farOK at hxy
  unfold farCOK at hc
  simp only [List.all_eq_true, List.mem_range] at hxy hc
  have hx := hxy i.val i.isLt j.val j.isLt
  have hk := hc s.val s.isLt i.val i.isLt j.val j.isLt
  rw [hn, Bool.false_or] at hx hk
  simp only [farXYN, Bool.and_eq_true, beq_iff_eq] at hx
  simp only [farCN, Nat.blt_eq] at hk
  obtain ⟨hA, hB⟩ := hx
  have cA := congrArg (Nat.cast : ℕ → ℤ) hA
  have cB := congrArg (Nat.cast : ℕ → ℤ) hB
  have ck := (Nat.cast_lt (α := ℤ)).mpr hk
  push_cast at cA cB ck
  simp only [farCert, fm1, fm2, fmj, fm0, fd, Ac_eq, Bc_eq, Cc_eq, fk1, fk2]
  refine ⟨by positivity, by positivity, by positivity, by positivity, by linear_combination cA,
    by linear_combination cB, ?_⟩
  ring_nf at ck ⊢
  linarith

theorem edge_at (p : ℕ) (hp : p < 108) :
    srcv p = (E.getD p (0, 0, 0, 0)).1.val ∧ ∀ j, dlv p j = dl (E.getD p (0, 0, 0, 0)) j := by
  have h := tables_ok.2.2.1
  unfold dlOK at h
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h p hp
  refine ⟨h1.symm, fun j => ?_⟩
  have hN := congrArg (Nat.cast : ℕ → ℤ) (h5 j.val j.isLt)
  push_cast at hN
  generalize E.getD p (0, 0, 0, 0) = e at h1 h2 h3 h4 ⊢
  obtain ⟨s1, s2, dx, dy⟩ := e
  simp only at h1 h2 h3 h4
  have ex : dx = (dxv p : ℤ) - 1 := by omega
  have ey : dy = (dyv p : ℤ) - 1 := by omega
  subst ex ey
  simp only [dlv, dl, Ac_eq, Bc_eq, Cc_eq, h1, h2]
  linear_combination hN

theorem edge_tab (p : ℕ) (hp : p < 108) :
    (E.getD p (0, 0, 0, 0)).1.val = srcv p ∧ (E.getD p (0, 0, 0, 0)).2.1.val = dstv p ∧
      (E.getD p (0, 0, 0, 0)).2.2.1 + 1 = (dxv p : ℤ) ∧ (E.getD p (0, 0, 0, 0)).2.2.2 + 1 = (dyv p : ℤ) := by
  have h := tables_ok.2.2.1
  unfold dlOK at h
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact (h p hp).1

theorem point_contra (x y : ℤ) (s : Fin 25) (i : Fin 12) (c1 c2 : ℤ) (u1 u2 u0 : ℤ) (hu0 : 0 < u0)
    (ha : u1 * (Ac i - Ac (nxt i)) + u2 * (Ac i - Ac (prv i)) = u0 * Ac i)
    (hb : u1 * (Bc i - Bc (nxt i)) + u2 * (Bc i - Bc (prv i)) = u0 * Bc i)
    (hc : u1 * (c1 - (Cc s i - Cc s (nxt i))) + u2 * (c2 - (Cc s i - Cc s (prv i))) + u0 * Cc s i ≤ u0 * 10)
    (e1 : pot (x, y, s) i - pot (x, y, s) (nxt i) = c1) (e2 : pot (x, y, s) i - pot (x, y, s) (prv i) = c2)
    (hF : 10 < pot (x, y, s) i) : False := by
  have m1 : u1 * (pot (x, y, s) i - pot (x, y, s) (nxt i)) = u1 * c1 := by rw [e1]
  have m2 : u2 * (pot (x, y, s) i - pot (x, y, s) (prv i)) = u2 * c2 := by rw [e2]
  have key := mul_lt_mul_of_pos_left hF hu0
  have ha' : (u1 * (Ac i - Ac (nxt i)) + u2 * (Ac i - Ac (prv i))) * x = u0 * Ac i * x := by rw [ha]
  have hb' : (u1 * (Bc i - Bc (nxt i)) + u2 * (Bc i - Bc (prv i))) * y = u0 * Bc i * y := by rw [hb]
  simp only [pot] at m1 m2 key
  nlinarith [ha', hb', m1, m2, key, hc]

theorem dvd_contra (x y : ℤ) (a b c g : ℤ) (ha : g ∣ a) (hb : g ∣ b) (hc : ¬ g ∣ c) (e : a * x + b * y = c) :
    False :=
  hc (e ▸ dvd_add (dvd_mul_of_dvd_left ha x) (dvd_mul_of_dvd_left hb y))

/-- Beyond F = 10 every vertex has a neighbor where F is one less. -/
theorem far_step (s : Fin 25) (i : Fin 12) (x y : ℤ) (h : F (x, y, s) = pot (x, y, s) i)
    (hF : 10 < F (x, y, s)) : ∃ w, G.Adj (x, y, s) w ∧ F w + 1 = F (x, y, s) := by
  have p1 : 0 ≤ pot (x, y, s) i - pot (x, y, s) (nxt i) := by have := le_F (x, y, s) (nxt i); omega
  have p2 : 0 ≤ pot (x, y, s) i - pot (x, y, s) (prv i) := by have := le_F (x, y, s) (prv i); omega
  have hv := tables_ok.2.2.2 s i (scl (pot (x, y, s) i - pot (x, y, s) (nxt i)))
    (scl (pot (x, y, s) i - pot (x, y, s) (prv i)))
  have q1 := scl_le _ p1
  have q2 := scl_le _ p2
  unfold ruleOK at hv
  split_ifs at hv with k0 k1 k2 k3
  · -- an edge that descends
    simp only [decide_eq_true_eq] at hv
    obtain ⟨hlen, hsrc, hdi, hdn, hdp⟩ := hv
    have hdi := dlv_neg _ _ hdi
    have hdn := dlv_le _ _ _ hdn
    have hdp := dlv_le _ _ _ hdp
    obtain ⟨hs0, hdl⟩ := edge_at _ hlen
    have hmem : E.getD (re s i (scl (pot (x, y, s) i - pot (x, y, s) (nxt i)))
        (scl (pot (x, y, s) i - pot (x, y, s) (prv i)))) (0, 0, 0, 0) ∈ E := by
      rw [List.getD_eq_getElem _ _ hlen]
      exact List.getElem_mem hlen
    rw [hdl] at hdi hdn hdp
    rw [hs0] at hsrc
    generalize E.getD (re s i (scl (pot (x, y, s) i - pot (x, y, s) (nxt i)))
        (scl (pot (x, y, s) i - pot (x, y, s) (prv i)))) (0, 0, 0, 0) = e at hmem hsrc hdi hdn hdp
    have hs : e.1 = s := Fin.ext hsrc
    have ha := adj_of_mem e hmem x y
    rw [hs] at ha
    refine ⟨_, ha, step_down _ _ ha (fun j => ?_)⟩
    have hsh := shift x y e j
    rw [hs] at hsh
    rw [hsh]
    have hst := (E_step e hmem j).1
    have hj := le_F (x, y, s) j
    by_cases hji : j = i
    · subst hji
      omega
    by_cases hjn : j = nxt i
    · subst hjn
      omega
    by_cases hjp : j = prv i
    · subst hjp
      omega
    have hna : nonadj i j := ⟨hji, hjn, hjp⟩
    have := far s i j (far_cert s i j hna) x y h hF
    omega
  · -- a corner point within F ≤ 10
    simp only [decide_eq_true_eq] at hv
    obtain ⟨hc1, hc2, hu0, ha, hb, hc⟩ := hv
    exact (point_contra x y s i _ _ _ _ _ hu0 ha hb hc (scl_eq _ p1 hc1) (scl_eq _ p2 hc2) (h ▸ hF)).elim
  · -- the line of the next facet has no lattice point
    simp only [decide_eq_true_eq] at hv
    obtain ⟨hc1, ha, hb, hc⟩ := hv
    have e1 := scl_eq _ p1 hc1
    generalize scl (pot (x, y, s) i - pot (x, y, s) (nxt i)) = c at e1 ha hb hc
    simp only [pot] at e1
    exact (dvd_contra x y _ _ _ _ ha hb hc (by linear_combination e1)).elim
  · -- the line of the previous facet has no lattice point
    simp only [decide_eq_true_eq] at hv
    obtain ⟨hc2, ha, hb, hc⟩ := hv
    have e2 := scl_eq _ p2 hc2
    generalize scl (pot (x, y, s) i - pot (x, y, s) (prv i)) = c at e2 ha hb hc
    simp only [pot] at e2
    exact (dvd_contra x y _ _ _ _ ha hb hc (by linear_combination e2)).elim

theorem far_desc (v : V) (hF : 10 < F v) : ∃ w, G.Adj v w ∧ F w + 1 = F v := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨i, hi⟩ := exists_F (x, y, s)
  exact far_step s i x y hi hF

/-- Three bounds pot a_k ≤ t and one linear fact px x + py y + q ≤ 0 at (x, y, s), with
multipliers whose x and y parts cancel and whose constants add up to a positive number, cannot
hold together. -/
theorem farkas_ub (x y : ℤ) (s : Fin 25) (a1 a2 a3 : Fin 12) (t l1 l2 l3 px py q lq : ℤ)
    (hc : 0 ≤ l1 ∧ 0 ≤ l2 ∧ 0 ≤ l3 ∧ 0 ≤ lq ∧
      l1 * Ac a1 + l2 * Ac a2 + l3 * Ac a3 + lq * px = 0 ∧
      l1 * Bc a1 + l2 * Bc a2 + l3 * Bc a3 + lq * py = 0 ∧
      0 < l1 * (Cc s a1 - t) + l2 * (Cc s a2 - t) + l3 * (Cc s a3 - t) + lq * q)
    (h1 : pot (x, y, s) a1 ≤ t) (h2 : pot (x, y, s) a2 ≤ t) (h3 : pot (x, y, s) a3 ≤ t)
    (h4 : px * x + py * y + q ≤ 0) : False := by
  obtain ⟨hl1, hl2, hl3, hlq, hx, hy, hk⟩ := hc
  have e1 := mul_le_mul_of_nonneg_left h1 hl1
  have e2 := mul_le_mul_of_nonneg_left h2 hl2
  have e3 := mul_le_mul_of_nonneg_left h3 hl3
  have e4 := mul_le_mul_of_nonneg_left h4 hlq
  have hx' : (l1 * Ac a1 + l2 * Ac a2 + l3 * Ac a3 + lq * px) * x = 0 := by rw [hx, zero_mul]
  have hy' : (l1 * Bc a1 + l2 * Bc a2 + l3 * Bc a3 + lq * py) * y = 0 := by rw [hy, zero_mul]
  simp only [pot] at e1 e2 e3
  nlinarith [e1, e2, e3, e4, hx', hy', hk]

theorem box_c0 : ∀ s : Fin 25, 0 < 1 * (Cc s 3 - 10) + 6 * (Cc s 11 - 10) + 0 * (Cc s 0 - 10) + 31 * 3 := by
  decide +kernel

theorem box_c1 : ∀ s : Fin 25, 0 < 5 * (Cc s 5 - 10) + 1 * (Cc s 10 - 10) + 0 * (Cc s 0 - 10) + 24 * 3 := by
  decide +kernel

theorem box_c2 : ∀ s : Fin 25, 0 < 6 * (Cc s 3 - 10) + 1 * (Cc s 6 - 10) + 0 * (Cc s 0 - 10) + 35 * 3 := by
  decide +kernel

theorem box_c3 : ∀ s : Fin 25, 0 < 5 * (Cc s 9 - 10) + 1 * (Cc s 11 - 10) + 0 * (Cc s 0 - 10) + 31 * 3 := by
  decide +kernel

theorem box_c4 : ∀ s : Fin 25, 0 < 5 * (Cc s 5 - (-1)) + 5 * (Cc s 11 - (-1)) + 0 * (Cc s 0 - (-1)) + 0 * 0 := by
  decide +kernel

/-- Every vertex with F at most 10 lies in the cells |x| ≤ 2, |y| ≤ 2 (one certificate per
direction for all classes). -/
theorem near_box (x y : ℤ) (s : Fin 25) (hF : F (x, y, s) ≤ 10) :
    -2 ≤ x ∧ x ≤ 2 ∧ -2 ≤ y ∧ y ≤ 2 := by
  have u := fun k => (le_F (x, y, s) k).trans hF
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hc
  · exact farkas_ub x y s 3 11 0 10 1 6 0 1 0 3 31 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, box_c0 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 5 10 0 10 5 1 0 (-1) 0 3 24 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, box_c1 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 3 6 0 10 6 1 0 0 1 3 35 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, box_c2 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 9 11 0 10 5 1 0 0 (-1) 3 31 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, box_c3 s⟩ (u _) (u _) (u _) (by omega)

theorem F_nonneg (v : V) : 0 ≤ F v := by
  obtain ⟨x, y, s⟩ := v
  by_contra hc
  have u := fun k => (le_F (x, y, s) k).trans (show F (x, y, s) ≤ -1 by omega)
  exact farkas_ub x y s 5 11 0 (-1) 5 5 0 0 0 0 0 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, box_c4 s⟩ (u _) (u _) (u _) (by norm_num)

/-- For the cell (a - 2, b - 2) and class s of the box, the position in E of an edge along which
F descends (0 where none is needed). -/
def hint (a b s : ℕ) : ℕ := 9235986859125342933146944284703973910106515750043019491986332980011514015840622575236594158236000683297808090331201122069735390870307840028056284168270158571462866042909164777020111646100930254931187828245861963448503891282111685280174169632819725151975503406490323633305984117402600143049389244864938535886019302115288849726992918743462194508189561401065701259698756327425343841615777637082874140144300180121718652626381859821344255589360016753489368998534028496799130741896802321071091711299740147577950282561323419653472522620220382797337294522845113722831172339642739807668718023971417820999658934075619840426584421328078880942011431866046613041004977425961522269566555313926939135764160568883249797127086133239803804049546741909640767219535680609526960059629637186436589388356832491304595043754014091687458479585757752046700101777174533174275634950021443473279458402926431250493667130733083393516415318156565004237014373090541596200005399410731419692829655846836816329697902309611411980819577934135823938386282009211358537009096599620626541070033345619385287336978359504824642125518211156151203148449177063706888871420748788478114805214639908127210733568 >>> (7 * ((a * 5 + b) * 25 + s)) % 2 ^ 7

/-- The near box in natural numbers: at the cell (a - 2, b - 2) and class s, potential i plus
24 + 6 a + 6 b, with non-negative coefficients. -/
def fnt (a b s : ℕ) (i : Fin 12) : ℕ :=
  tgetN 23621459726592 4 i.val * a + tgetN 136119179083797 4 i.val * b + tgetN 36006003599247547650409904823971790756128962512789648980254600626267053237382095817847535902883515580256852183158760231750280552056637264108335211558536773249014601475594939519489079333202024592176881254945318481635827577317513130940998909331742752103265956319864954081460594181783387796421564417887780592889441017316124943410011228934433751070535227423868452180315364398938663252608400671556558098562480550151678165977446778403342654499814783297497774331643844301084191335563776392644225201999511302861589887489174687285733813514710856698920 6 (s * 12 + i.val)

def FN (a b s : ℕ) : ℕ := max (max (max (max (max (max (max (max (max (max (max (fnt a b s 0) (fnt a b s 1)) (fnt a b s 2)) (fnt a b s 3)) (fnt a b s 4)) (fnt a b s 5)) (fnt a b s 6)) (fnt a b s 7)) (fnt a b s 8)) (fnt a b s 9)) (fnt a b s 10)) (fnt a b s 11)

theorem fnt_tab : ∀ s : Fin 25, ∀ i : Fin 12, (tgetN 23621459726592 4 i.val : ℤ) = Ac i + 6 ∧
    (tgetN 136119179083797 4 i.val : ℤ) = Bc i + 6 ∧
    (tgetN 36006003599247547650409904823971790756128962512789648980254600626267053237382095817847535902883515580256852183158760231750280552056637264108335211558536773249014601475594939519489079333202024592176881254945318481635827577317513130940998909331742752103265956319864954081460594181783387796421564417887780592889441017316124943410011228934433751070535227423868452180315364398938663252608400671556558098562480550151678165977446778403342654499814783297497774331643844301084191335563776392644225201999511302861589887489174687285733813514710856698920 6 (s.val * 12 + i.val) : ℤ) = Cc s i - Ac i * 2 - Bc i * 2 + 24 := by
  decide +kernel

theorem fnt_eq (a b : ℕ) (s : Fin 25) (i : Fin 12) :
    (fnt a b s.val i : ℤ) = pot ((a : ℤ) - 2, (b : ℤ) - 2, s) i + (24 + 6 * a + 6 * b) := by
  obtain ⟨h1, h2, h3⟩ := fnt_tab s i
  simp only [fnt, pot]
  push_cast
  rw [h1, h2, h3]
  ring

theorem FN_eq (a b : ℕ) (s : Fin 25) :
    (FN a b s.val : ℤ) = F ((a : ℤ) - 2, (b : ℤ) - 2, s) + (24 + 6 * a + 6 * b) := by
  simp only [FN, F, Nat.cast_max, fnt_eq, max_add_add_right]

/-- Every vertex of the box with F at most 10, other than v0, has a neighbor where F is one less:
the edge at position hint (FN of the neighbor + 1 + (6 + 6) 1 = FN + 6 dx' + 6 dy', with
dx' = dx + 1 and dy' = dy + 1). -/
def nearOK : Bool :=
  (List.range 5).all fun a => (List.range 5).all fun b => (List.range 25).all fun s =>
    Nat.blt (34 + 6 * a + 6 * b) (FN a b s) || (a == 2 && b == 2 && s == 24) ||
      (Nat.blt (hint a b s) 108 && srcv (hint a b s) == s && Nat.ble 1 (a + dxv (hint a b s)) &&
        Nat.ble 1 (b + dyv (hint a b s)) &&
        FN (a + dxv (hint a b s) - 1) (b + dyv (hint a b s) - 1) (dstv (hint a b s)) + 1 + 12 ==
          FN a b s + 6 * dxv (hint a b s) + 6 * dyv (hint a b s))

theorem nearOK_eq : nearOK = true := by
  decide +kernel

theorem near_desc (v : V) (hF : F v ≤ 10) (hv : v ≠ v0) : ∃ w, G.Adj v w ∧ F w + 1 = F v := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨hx1, hx2, hy1, hy2⟩ := near_box x y s hF
  have h := nearOK_eq
  unfold nearOK at h
  simp only [List.all_eq_true, List.mem_range] at h
  have h' := h (x + 2).toNat (by omega) (y + 2).toNat (by omega) s.val s.isLt
  have ex : (((x + 2).toNat : ℕ) : ℤ) - 2 = x := by omega
  have ey : (((y + 2).toNat : ℕ) : ℤ) - 2 = y := by omega
  generalize (x + 2).toNat = a at h' ex
  generalize (y + 2).toNat = b at h' ey
  have fv := FN_eq a b s
  rw [ex, ey] at fv
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, beq_iff_eq] at h'
  rcases h' with (h1 | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨⟨⟨hlen, hs⟩, hdx⟩, hdy⟩, hfe⟩
  · have c1 := (Nat.cast_lt (α := ℤ)).mpr h1
    push_cast at c1
    omega
  · exfalso
    apply hv
    have hx0 : x = 0 := by omega
    have hy0 : y = 0 := by omega
    have hs0 : s = 24 := Fin.ext (by rw [h3]; rfl)
    subst hx0 hy0 hs0
    rfl
  · obtain ⟨e1, e2, e3, e4⟩ := edge_tab _ hlen
    have he : E.getD (hint a b s.val) (0, 0, 0, 0) ∈ E := by
      rw [List.getD_eq_getElem _ _ hlen]
      exact List.getElem_mem hlen
    rw [← e2] at hfe
    generalize E.getD (hint a b s.val) (0, 0, 0, 0) = e at he e1 e2 e3 e4 hfe
    obtain ⟨s1, s2, dx, dy⟩ := e
    simp only at e1 e2 e3 e4 hfe
    have hs1 : s1 = s := Fin.ext (e1.trans hs)
    have ha := adj_of_mem _ he x y
    simp only at ha
    rw [hs1] at ha
    refine ⟨_, ha, ?_⟩
    have fw := FN_eq (a + dxv (hint a b s.val) - 1) (b + dyv (hint a b s.val) - 1) s2
    have cw1 : (((a + dxv (hint a b s.val) - 1 : ℕ) : ℤ)) - 2 = x + dx := by omega
    have cw2 : (((b + dyv (hint a b s.val) - 1 : ℕ) : ℤ)) - 2 = y + dy := by omega
    rw [cw1, cw2] at fw
    have cf := congrArg (Nat.cast : ℕ → ℤ) hfe
    push_cast at cf
    omega

theorem desc (v : V) (hv : v ≠ v0) : ∃ w, G.Adj v w ∧ F w + 1 = F v := by
  by_cases hF : F v ≤ 10
  · exact near_desc v hF hv
  · exact far_desc v (by omega)

theorem dist_eq_of_potential {W : Type*} (H : SimpleGraph W) (w0 : W) (f : W → ℕ)
    (h0 : f w0 = 0) (hlip : ∀ u w, H.Adj u w → f w ≤ f u + 1)
    (hdesc : ∀ v, v ≠ w0 → ∃ w, H.Adj v w ∧ f w + 1 = f v) (v : W) :
    H.dist w0 v = f v := by
  have up : ∀ n, ∀ v, f v = n → ∃ p : H.Walk w0 v, p.length = n := by
    intro n
    induction n with
    | zero =>
      intro v hv
      by_cases hv0 : v = w0
      · subst hv0
        exact ⟨SimpleGraph.Walk.nil, rfl⟩
      · obtain ⟨w, -, hw⟩ := hdesc v hv0
        omega
    | succ n ih =>
      intro v hv
      have hv0 : v ≠ w0 := by
        rintro rfl
        omega
      obtain ⟨w, hvw, hw⟩ := hdesc v hv0
      obtain ⟨p, hp⟩ := ih w (by omega)
      exact ⟨p.concat hvw.symm, by rw [SimpleGraph.Walk.length_concat, hp]⟩
  have low : ∀ (u : W) (p : H.Walk u v), f v ≤ f u + p.length := by
    intro u p
    induction p with
    | nil => simp
    | cons h p ih =>
      rw [SimpleGraph.Walk.length_cons]
      have := hlip _ _ h
      omega
  obtain ⟨p, hp⟩ := up (f v) v rfl
  apply le_antisymm
  · exact (H.dist_le p).trans hp.le
  · obtain ⟨q, hq⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist (G := H) ⟨p⟩
    have := low w0 q
    omega

/-- The graph distance from v0 is the largest facet potential. -/
theorem dist_eq (v : V) : G.dist v0 v = (F v).toNat := by
  apply dist_eq_of_potential G v0 (fun v => (F v).toNat)
  · show (F v0).toNat = 0
    decide
  · intro u w h
    have := lip u w h
    have := F_nonneg w
    have := F_nonneg u
    show (F w).toNat ≤ (F u).toNat + 1
    omega
  · intro v hv
    obtain ⟨w, hw, he⟩ := desc v hv
    refine ⟨w, hw, ?_⟩
    have := F_nonneg w
    show (F w).toNat + 1 = (F v).toNat
    omega


/-! ## Counting the spheres

The sphere F = n splits into pieces: class s and the first facet i attaining the maximum. The
gradient of facet i is gc i times the primitive vector (Ap i, Bp i), so the points of class s with
pot_i = n lie on the line Ap i x + Bp i y = c with c = lev s i n, and only when gc i divides
n - Cc s i. That line is par s i c u = (al i c + Bp i u, be i c - Ap i u), and potential j is
ka i j c + Dm i j u + Cc s j there (`pot_par`). The previous facet bounds u from above, the next one
from below, and for n ≥ 5 the other facets lie below by Farkas certificates (`certG_ok`,
`certC_ok`). So each piece is an interval of integers (`piece_eq`), the sphere size is a sum of floor
quotients (`cnt_eq_S`), and shifting n by 66 moves every quotient by an integer (`inner_shift`,
`S_shift`). The kernel checks run over natural numbers in loops by the recursor of ℕ (`allR`,
`sumR`, `maxR`), on tables packed into natural numbers (`ctabN`). The section lives in the namespace
`Count`; `gf`, `recur`, `controls`, `a_step` and `a_closed` are restated after it. -/

namespace Count

/-- Field k of the B-bit fields packed in T. -/
def ctabN (T B k : ℕ) : ℕ := Nat.mod (Nat.shiftRight T (Nat.mul B k)) (Nat.pow 2 B)

/-- f 0 && ... && f (n - 1), by the recursor of ℕ: the kernel's cheapest loop. -/
noncomputable def allR (n : ℕ) (f : ℕ → Bool) : Bool := Nat.rec true (fun k acc => f k && acc) n

theorem allR_iff (n : ℕ) (f : ℕ → Bool) : allR n f = true ↔ ∀ k, k < n → f k = true := by
  induction n with
  | zero => exact ⟨fun _ k hk => absurd hk (Nat.not_lt_zero k), fun _ => rfl⟩
  | succ n ih =>
    show (f n && allR n f) = true ↔ _
    rw [Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ k hk
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | h
      · exact h2 k h
      · exact h ▸ h1
    · intro h
      exact ⟨h n (Nat.lt_succ_self n), fun k hk => h k (Nat.lt_succ_of_lt hk)⟩

/-- f 0 + ... + f (n - 1), by the recursor of ℕ. -/
noncomputable def sumR (n : ℕ) (f : ℕ → ℕ) : ℕ := Nat.rec 0 (fun k acc => Nat.add (f k) acc) n

theorem sumR_eq (n : ℕ) (f : ℕ → ℕ) : sumR n f = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show Nat.add (f n) (sumR n f) = _
    rw [Finset.sum_range_succ, ← ih, Nat.add_eq, Nat.add_comm]

/-- The largest of f 0, ..., f (n - 1), and 0 for n = 0, by the recursor of ℕ. -/
noncomputable def maxR (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec 0 (fun k acc => cond (Nat.ble (f k) acc) acc (f k)) n

theorem maxR_succ (n : ℕ) (f : ℕ → ℕ) : maxR (n + 1) f = max (f n) (maxR n f) := by
  show cond (Nat.ble (f n) (maxR n f)) (maxR n f) (f n) = _
  cases hb : Nat.ble (f n) (maxR n f)
  · have h : ¬ f n ≤ maxR n f := fun h => by
      rw [Nat.ble_eq_true_of_le h] at hb
      exact Bool.noConfusion hb
    exact (max_eq_left (not_le.mp h).le).symm
  · exact (max_eq_right (Nat.le_of_ble_eq_true hb)).symm

theorem maxR_le (n : ℕ) (f : ℕ → ℕ) (c : ℕ) (h : ∀ k, k < n → f k ≤ c) : maxR n f ≤ c := by
  induction n with
  | zero => exact Nat.zero_le c
  | succ n ih =>
    rw [maxR_succ]
    exact max_le (h n (Nat.lt_succ_self n)) (ih (fun k hk => h k (Nat.lt_succ_of_lt hk)))

theorem le_maxR (n : ℕ) (f : ℕ → ℕ) (k : ℕ) (hk : k < n) : f k ≤ maxR n f := by
  induction n with
  | zero => exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
    rw [maxR_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | h
    · exact le_trans (ih h) (le_max_right _ _)
    · rw [h]
      exact le_max_left _ _

theorem nmod (x y : ℕ) : Nat.mod x y = x % y := rfl

theorem ndiv (x y : ℕ) : Nat.div x y = x / y := rfl

/-- f a && ... && f (a + w - 1): one piece of a kernel check. -/
noncomputable def allI (a w : ℕ) (f : ℕ → Bool) : Bool := allR w fun t => f (Nat.add a t)

theorem allI_get (a w : ℕ) (f : ℕ → Bool) (h : allI a w f = true) (k : ℕ) (h1 : a ≤ k)
    (h2 : k < a + w) : f k = true := by
  have := (allR_iff _ _).1 h (k - a) (by omega)
  rwa [Nat.add_eq, Nat.add_sub_cancel' h1] at this

/-- The potential tables of the distance part as natural numbers. -/
def AW (i : ℕ) : ℕ := tgetN 413827270140472650 5 i

def BW (i : ℕ) : ℕ := tgetN 636932433131153775 5 i

def CW (s i : ℕ) : ℕ := tgetN (CcT s) 5 i

theorem A_W (i : Fin 12) : Ac i = (AW i.val : ℤ) - 16 := rfl

theorem B_W (i : Fin 12) : Bc i = (BW i.val : ℤ) - 16 := rfl

theorem C_W (s : Fin 25) (i : Fin 12) : Cc s i = (CW s.val i.val : ℤ) - 16 := rfl

def gcV (k : ℕ) : ℕ := ctabN 4095 1 k

def gcN (k : ℕ) : ℤ := (gcV k : ℤ)

def gc (i : Fin 12) : ℤ := gcN i.val

def ApV (k : ℕ) : ℕ := ctabN 23621459726592 4 k

def ApN (k : ℕ) : ℤ := (ApV k : ℤ) - 6

def Ap (i : Fin 12) : ℤ := ApN i.val

def BpV (k : ℕ) : ℕ := ctabN 136119179083797 4 k

def BpN (k : ℕ) : ℤ := (BpV k : ℤ) - 6

def Bp (i : Fin 12) : ℤ := BpN i.val

def alV (k : ℕ) : ℕ := ctabN 4757025 2 k

def alN (k : ℕ) : ℤ := (alV k : ℤ) - 1

def al (i : Fin 12) : ℤ := alN i.val

def beV (k : ℕ) : ℕ := ctabN 9838920 2 k

def beN (k : ℕ) : ℤ := (beV k : ℤ) - 1

def be (i : Fin 12) : ℤ := beN i.val

def primK : PLift (∀ i : Fin 12, Ac i = gc i * Ap i ∧ Bc i = gc i * Bp i ∧ 0 < gc i ∧ al i * Ap i + be i * Bp i = 1) :=
  ⟨by decide +kernel⟩

theorem prim : ∀ i : Fin 12, Ac i = gc i * Ap i ∧ Bc i = gc i * Bp i ∧ 0 < gc i ∧ al i * Ap i + be i * Bp i = 1 := primK.down

/-- Potential j changes by Dm i j along the line of facet i, per lattice step. -/
def Dm (i j : Fin 12) : ℤ := Ac j * Bp i - Bc j * Ap i

def ka (i j : Fin 12) : ℤ := Ac j * al i + Bc j * be i

def orientK : PLift (∀ i : Fin 12, 0 < Dm i (i - 1) ∧ Dm i (i + 1) < 0) :=
  ⟨by decide +kernel⟩

theorem orient : ∀ i : Fin 12, 0 < Dm i (i - 1) ∧ Dm i (i + 1) < 0 := orientK.down

/-- The point with parameter u on the line Ap i x + Bp i y = c, in class s. -/
def par (s : Fin 25) (i : Fin 12) (c u : ℤ) : V :=
  (al i * c + Bp i * u, be i * c - Ap i * u, s)

theorem pot_par (s : Fin 25) (i j : Fin 12) (c u : ℤ) :
    pot (par s i c u) j = ka i j * c + Dm i j * u + Cc s j := by
  simp only [pot, par, ka, Dm]
  ring

theorem par_inv (v : V) (i : Fin 12) :
    v = par v.2.2 i (Ap i * v.1 + Bp i * v.2.1) (be i * v.1 - al i * v.2.1) := by
  obtain ⟨x, y, s⟩ := v
  have hb := (prim i).2.2.2
  simp only [par, Prod.mk.injEq, and_true]
  constructor
  · linear_combination (-x) * hb
  · linear_combination (-y) * hb

theorem pot_lev (v : V) (i : Fin 12) : pot v i = gc i * (Ap i * v.1 + Bp i * v.2.1) + Cc v.2.2 i := by
  obtain ⟨h1, h2, -, -⟩ := prim i
  simp only [pot]
  rw [h1, h2]
  ring

theorem par_inj (s : Fin 25) (i : Fin 12) (c : ℤ) : Function.Injective (par s i c) := by
  intro u u' h
  simp only [par, Prod.mk.injEq] at h
  have hb := (prim i).2.2.2
  have h1 : Bp i * (u - u') = 0 := by linarith [h.1]
  have h2 : Ap i * (u - u') = 0 := by linarith [h.2.1]
  have h3 : (u - u') = (u - u') * (al i * Ap i + be i * Bp i) := by rw [hb, mul_one]
  have : u - u' = 0 := by
    rw [h3]
    linear_combination (al i) * h2 + (be i) * h1
  linarith

/-- Some facet attains the maximum. -/
theorem F_attained (v : V) : ∃ k : Fin 12, pot v k = F v := by
  by_contra hne
  have h : ∀ k, pot v k ≤ F v - 1 := fun k => by
    have h1 := le_F v k
    have h2 : pot v k ≠ F v := fun e => hne ⟨k, e⟩
    omega
  have := F_le v (F v - 1) (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7) (h 8) (h 9) (h 10) (h 11)
  omega

/-- The first facet attaining the maximum. -/
noncomputable def fi (v : V) : Fin 12 := Fin.find (fun k => pot v k = F v) (F_attained v)

theorem fi_spec (v : V) : pot v (fi v) = F v ∧ ∀ j, j < fi v → pot v j < F v :=
  ⟨Fin.find_spec (F_attained v), fun j hj =>
    lt_of_le_of_ne (le_F v j) (Fin.find_min (F_attained v) hj)⟩

theorem fi_iff (v : V) (i : Fin 12) : fi v = i ↔ pot v i = F v ∧ ∀ j, j < i → pot v j < F v := by
  constructor
  · rintro rfl
    exact fi_spec v
  · rintro ⟨h1, h2⟩
    obtain ⟨g1, g2⟩ := fi_spec v
    rcases lt_trichotomy (fi v) i with h | h | h
    · exact absurd g1 (ne_of_lt (h2 _ h))
    · exact h
    · exact absurd h1 (ne_of_lt (g2 _ h))

theorem ite01 (c : Prop) [Decidable c] : (0 : ℤ) ≤ (if c then 1 else 0) ∧ (if c then 1 else 0 : ℤ) ≤ 1 := by
  split_ifs <;> norm_num

/-- On the sphere F = n, the first maximal facet is i exactly when potential i is n and every
potential j is at most n - [j < i]. -/
theorem piece_iff (v : V) (i : Fin 12) (n : ℤ) :
    (F v = n ∧ fi v = i) ↔ (pot v i = n ∧ ∀ j, pot v j ≤ n - (if j < i then 1 else 0)) := by
  rw [fi_iff]
  constructor
  · rintro ⟨rfl, h1, h2⟩
    refine ⟨h1, fun j => ?_⟩
    split_ifs with hj
    · have := h2 j hj
      omega
    · have := le_F v j
      omega
  · rintro ⟨h1, h2⟩
    have h3 : ∀ j, pot v j ≤ n := fun j => le_trans (h2 j) (sub_le_self n (ite01 _).1)
    have hF : F v = n := le_antisymm (F_le_all v n h3) (h1 ▸ le_F v i)
    refine ⟨hF, hF ▸ h1, fun j hj => ?_⟩
    have := h2 j
    rw [if_pos hj] at this
    omega

/-- The previous and the next facet around the growth polygon, and [i - 1 < i], [i + 1 < i]. -/
def prevF (i : ℕ) : ℕ := Nat.mod (Nat.add i 11) 12

def nextF (i : ℕ) : ℕ := Nat.mod (Nat.add i 1) 12

def ehV (k : ℕ) : ℕ := ctabN 4094 1 k

def ekV (k : ℕ) : ℕ := ctabN 2048 1 k

def fin_prevK : PLift (∀ i : Fin 12, (i - 1).val = prevF i.val ∧ (if i - 1 < i then (1 : ℤ) else 0) = (ehV i.val : ℤ)) :=
  ⟨by decide +kernel⟩

theorem fin_prev : ∀ i : Fin 12, (i - 1).val = prevF i.val ∧ (if i - 1 < i then (1 : ℤ) else 0) = (ehV i.val : ℤ) := fin_prevK.down

def fin_nextK : PLift (∀ i : Fin 12, (i + 1).val = nextF i.val ∧ (if i + 1 < i then (1 : ℤ) else 0) = (ekV i.val : ℤ)) :=
  ⟨by decide +kernel⟩

theorem fin_next : ∀ i : Fin 12, (i + 1).val = nextF i.val ∧ (if i + 1 < i then (1 : ℤ) else 0) = (ekV i.val : ℤ) := fin_nextK.down

/-! The Farkas multipliers (cf1, cf2, cf3, cf0) of the facet pair (i, j): cf1 times
(pot_(i-1) ≤ pot_i - [i-1 < i]) plus cf2 times (pot_(i+1) ≤ pot_i - [i+1 < i]) plus cf3 times
(pot_i ≤ pot_j) plus cf0 times (5 ≤ pot_i) is a contradiction, for every class. -/

def cf1V (k : ℕ) : ℕ := ctabN 3395333586145692928345196731582966043409932085157138571716619144355923149966945703988125943095609164335329004779932431480431949127973972766513416204734866843765638303747236582802809530194762745866761882071124184150642508105434062608446674415178010395934720 6 k

def cf2V (k : ℕ) : ℕ := ctabN 779270762465824409738425760026362044491853916876079006041088215496188475809464343010064027959138860326567287335121683106318404529141207399295616406009730801356084747931575831918790075587298682690291496173497383936 5 k

def cf3V (k : ℕ) : ℕ := ctabN 695005900431045794449516257104667567229853763596736790796817618102829624713133528612639633916672376231021330884965683278453233547924841384850577336649812798513443589317519945968686301719089178745070723695475220480 5 k

def cf0V (k : ℕ) : ℕ := ctabN 1364502151579807392017550337392588261730970667418772609362908349657664301104998335074941677011070675201926543599126906086771456 3 k

def cf1 (i j : Fin 12) : ℤ := (cf1V (j.val + 12 * i.val) : ℤ)

def cf2 (i j : Fin 12) : ℤ := (cf2V (j.val + 12 * i.val) : ℤ)

def cf3 (i j : Fin 12) : ℤ := (cf3V (j.val + 12 * i.val) : ℤ)

def cf0 (i j : Fin 12) : ℤ := (cf0V (j.val + 12 * i.val) : ℤ)

/-- The class-independent part of the certificate of (i, j): nonnegative multipliers whose
combination of the gradients vanishes. -/
def certG (i j : Fin 12) : Prop :=
  let h := i - 1
  let k := i + 1
  0 ≤ cf1 i j ∧ 0 ≤ cf2 i j ∧ 0 ≤ cf3 i j ∧ 0 ≤ cf0 i j ∧
    cf1 i j * (Ac h - Ac i) + cf2 i j * (Ac k - Ac i) + cf3 i j * (Ac i - Ac j) - cf0 i j * Ac i = 0 ∧
    cf1 i j * (Bc h - Bc i) + cf2 i j * (Bc k - Bc i) + cf3 i j * (Bc i - Bc j) - cf0 i j * Bc i = 0

/-- The part of the certificate of (i, j) for class s: the combination of the constants is positive. -/
def certC (s : Fin 25) (i j : Fin 12) : Prop :=
  let h := i - 1
  let k := i + 1
  0 < cf1 i j * (Cc s h - Cc s i + (if h < i then 1 else 0)) +
    cf2 i j * (Cc s k - Cc s i + (if k < i then 1 else 0)) + cf3 i j * (Cc s i - Cc s j) +
    cf0 i j * (5 - Cc s i)

/-- j is i or a neighbour of i around the growth polygon. -/
def nearB (i j : ℕ) : Bool := Nat.beq j i || Nat.beq j (nextF i) || Nat.beq j (prevF i)

/-- certG in natural numbers: Ac = AW - 16, Bc = BW - 16, the negative terms moved across. -/
def certGN (i j : ℕ) : Bool :=
  Nat.beq (Nat.add (Nat.add (Nat.add (Nat.mul (cf1V (Nat.add j (Nat.mul 12 i))) (AW (prevF i))) (Nat.mul (cf2V (Nat.add j (Nat.mul 12 i))) (AW (nextF i)))) (Nat.mul (cf3V (Nat.add j (Nat.mul 12 i))) (AW i))) (Nat.mul (cf0V (Nat.add j (Nat.mul 12 i))) 16))
      (Nat.add (Nat.mul (Nat.add (Nat.add (cf1V (Nat.add j (Nat.mul 12 i))) (cf2V (Nat.add j (Nat.mul 12 i)))) (cf0V (Nat.add j (Nat.mul 12 i)))) (AW i)) (Nat.mul (cf3V (Nat.add j (Nat.mul 12 i))) (AW j))) &&
    Nat.beq (Nat.add (Nat.add (Nat.add (Nat.mul (cf1V (Nat.add j (Nat.mul 12 i))) (BW (prevF i))) (Nat.mul (cf2V (Nat.add j (Nat.mul 12 i))) (BW (nextF i)))) (Nat.mul (cf3V (Nat.add j (Nat.mul 12 i))) (BW i))) (Nat.mul (cf0V (Nat.add j (Nat.mul 12 i))) 16))
      (Nat.add (Nat.mul (Nat.add (Nat.add (cf1V (Nat.add j (Nat.mul 12 i))) (cf2V (Nat.add j (Nat.mul 12 i)))) (cf0V (Nat.add j (Nat.mul 12 i)))) (BW i)) (Nat.mul (cf3V (Nat.add j (Nat.mul 12 i))) (BW j)))

/-- certC in natural numbers: Cc = CW - 16, the negative terms moved across. -/
def certCN (s i j : ℕ) : Bool :=
  Nat.blt (Nat.add (Nat.mul (Nat.add (Nat.add (cf1V (Nat.add j (Nat.mul 12 i))) (cf2V (Nat.add j (Nat.mul 12 i)))) (cf0V (Nat.add j (Nat.mul 12 i)))) (CW s i)) (Nat.mul (cf3V (Nat.add j (Nat.mul 12 i))) (CW s j)))
    (Nat.add (Nat.add (Nat.add (Nat.mul (cf1V (Nat.add j (Nat.mul 12 i))) (Nat.add (CW s (prevF i)) (ehV i))) (Nat.mul (cf2V (Nat.add j (Nat.mul 12 i))) (Nat.add (CW s (nextF i)) (ekV i)))) (Nat.mul (cf3V (Nat.add j (Nat.mul 12 i))) (CW s i))) (Nat.mul (cf0V (Nat.add j (Nat.mul 12 i))) 21))

def certGK : PLift ((allR 12 fun i => allR 12 fun j => nearB i j || certGN i j) = true) :=
  ⟨by decide +kernel⟩

/-- The constant parts of the certificates for class s. -/
noncomputable def certS (s : ℕ) : Bool := allR 12 fun i => allR 12 fun j => nearB i j || certCN s i j

/-! The constant parts, checked by the kernel in pieces of consecutive classes. -/

def certCK0 : PLift (allI 0 10 certS = true) :=
  ⟨by decide +kernel⟩

def certCK1 : PLift (allI 10 10 certS = true) :=
  ⟨by decide +kernel⟩

def certCK2 : PLift (allI 20 5 certS = true) :=
  ⟨by decide +kernel⟩

theorem cert_ok (s : ℕ) (hs : s < 25) : certS s = true := by
  rcases (show s < 10 ∨ (10 ≤ s ∧ s < 20) ∨ 20 ≤ s by omega) with h | h | h
  · exact allI_get _ _ _ certCK0.down s (by omega) (by omega)
  · exact allI_get _ _ _ certCK1.down s (by omega) (by omega)
  · exact allI_get _ _ _ certCK2.down s (by omega) (by omega)

theorem beq_ff (x y : ℕ) (h : x ≠ y) : Nat.beq x y = false := by
  cases hb : Nat.beq x y
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem near_false (i j : Fin 12) (e1 : j ≠ i - 1) (e2 : j ≠ i) (e3 : j ≠ i + 1) :
    nearB i.val j.val = false := by
  obtain ⟨a1, -⟩ := fin_prev i
  obtain ⟨b1, -⟩ := fin_next i
  have n1 : j.val ≠ i.val := fun h => e2 (Fin.ext h)
  have n2 : j.val ≠ nextF i.val := fun h => e3 (Fin.ext (h.trans b1.symm))
  have n3 : j.val ≠ prevF i.val := fun h => e1 (Fin.ext (h.trans a1.symm))
  rw [nearB, beq_ff _ _ n1, beq_ff _ _ n2, beq_ff _ _ n3]
  rfl

/-- The gradient parts of the certificates hold in the integers: the natural-number check moved
across. -/
theorem certG_ok (i j : Fin 12) (e1 : j ≠ i - 1) (e2 : j ≠ i) (e3 : j ≠ i + 1) : certG i j := by
  obtain ⟨a1, -⟩ := fin_prev i
  obtain ⟨b1, -⟩ := fin_next i
  have hk := (allR_iff _ _).1 ((allR_iff _ _).1 certGK.down i.val i.isLt) j.val j.isLt
  rw [near_false i j e1 e2 e3, Bool.false_or] at hk
  simp only [certGN, Bool.and_eq_true, Nat.beq_eq, Nat.add_eq, Nat.mul_eq] at hk
  obtain ⟨hA, hB⟩ := hk
  have cA := congrArg (Nat.cast : ℕ → ℤ) hA
  have cB := congrArg (Nat.cast : ℕ → ℤ) hB
  push_cast at cA cB
  simp only [certG, cf1, cf2, cf3, cf0, A_W, B_W, a1, b1]
  refine ⟨by positivity, by positivity, by positivity, by positivity, by linear_combination cA,
    by linear_combination cB⟩

/-- The constant parts of the certificates hold in the integers: the natural-number check moved
across. -/
theorem certC_ok (s : Fin 25) (i j : Fin 12) (e1 : j ≠ i - 1) (e2 : j ≠ i) (e3 : j ≠ i + 1) :
    certC s i j := by
  obtain ⟨a1, a2⟩ := fin_prev i
  obtain ⟨b1, b2⟩ := fin_next i
  have hk := (allR_iff _ _).1 ((allR_iff _ _).1 (cert_ok s.val s.isLt) i.val i.isLt) j.val j.isLt
  rw [near_false i j e1 e2 e3, Bool.false_or] at hk
  simp only [certCN, Nat.blt_eq, Nat.add_eq, Nat.mul_eq] at hk
  have ck := (Nat.cast_lt (α := ℤ)).mpr hk
  push_cast at ck
  simp only [certC, cf1, cf2, cf3, cf0, a2, b2, C_W, a1, b1]
  ring_nf at ck ⊢
  linarith

theorem farkas4 (v : V) (h i k j : Fin 12) (e1 e2 r l1 l2 l3 l0 : ℤ)
    (hl : 0 ≤ l1 ∧ 0 ≤ l2 ∧ 0 ≤ l3 ∧ 0 ≤ l0)
    (hx : l1 * (Ac h - Ac i) + l2 * (Ac k - Ac i) + l3 * (Ac i - Ac j) - l0 * Ac i = 0)
    (hy : l1 * (Bc h - Bc i) + l2 * (Bc k - Bc i) + l3 * (Bc i - Bc j) - l0 * Bc i = 0)
    (hc : 0 < l1 * (Cc v.2.2 h - Cc v.2.2 i + e1) + l2 * (Cc v.2.2 k - Cc v.2.2 i + e2) +
      l3 * (Cc v.2.2 i - Cc v.2.2 j) + l0 * (r - Cc v.2.2 i))
    (f1 : pot v h ≤ pot v i - e1) (f2 : pot v k ≤ pot v i - e2) (f3 : pot v i ≤ pot v j)
    (f0 : r ≤ pot v i) : False := by
  have g1 := mul_nonpos_of_nonneg_of_nonpos hl.1 (show pot v h - pot v i + e1 ≤ 0 by linarith)
  have g2 := mul_nonpos_of_nonneg_of_nonpos hl.2.1 (show pot v k - pot v i + e2 ≤ 0 by linarith)
  have g3 := mul_nonpos_of_nonneg_of_nonpos hl.2.2.1 (show pot v i - pot v j ≤ 0 by linarith)
  have g0 := mul_nonpos_of_nonneg_of_nonpos hl.2.2.2 (show r - pot v i ≤ 0 by linarith)
  have e : l1 * (pot v h - pot v i + e1) + l2 * (pot v k - pot v i + e2) +
      l3 * (pot v i - pot v j) + l0 * (r - pot v i) =
      l1 * (Cc v.2.2 h - Cc v.2.2 i + e1) + l2 * (Cc v.2.2 k - Cc v.2.2 i + e2) +
        l3 * (Cc v.2.2 i - Cc v.2.2 j) + l0 * (r - Cc v.2.2 i) := by
    simp only [pot]
    linear_combination v.1 * hx + v.2.1 * hy
  linarith

/-- The level of the line of facet i through the points of class s with pot_i = n. -/
def lev (s : Fin 25) (i : Fin 12) (n : ℤ) : ℤ := (n - Cc s i) / gc i

theorem lev_mul (s : Fin 25) (i : Fin 12) (n : ℤ) (hd : (n - Cc s i) % gc i = 0) :
    gc i * lev s i n = n - Cc s i :=
  Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hd)

/-- The bound R in Dm i j * u ≤ R that says pot_j ≤ n - [j < i] on the piece (s, i). -/
def Rb (s : Fin 25) (i j : Fin 12) (n : ℤ) : ℤ :=
  n - (if j < i then 1 else 0) - ka i j * lev s i n - Cc s j

def hi (s : Fin 25) (i : Fin 12) (n : ℤ) : ℤ := Rb s i (i - 1) n / Dm i (i - 1)

def lo (s : Fin 25) (i : Fin 12) (n : ℤ) : ℤ := -(Rb s i (i + 1) n / (-Dm i (i + 1)))

theorem pot_le_iff (s : Fin 25) (i j : Fin 12) (n u : ℤ) :
    pot (par s i (lev s i n) u) j ≤ n - (if j < i then 1 else 0) ↔ Dm i j * u ≤ Rb s i j n := by
  rw [pot_par, Rb]
  constructor <;> intro h <;> linarith

theorem le_hi_iff (s : Fin 25) (i : Fin 12) (n u : ℤ) :
    u ≤ hi s i n ↔ Dm i (i - 1) * u ≤ Rb s i (i - 1) n := by
  rw [hi, Int.le_ediv_iff_mul_le (orient i).1, mul_comm]

theorem lo_le_iff (s : Fin 25) (i : Fin 12) (n u : ℤ) :
    lo s i n ≤ u ↔ Dm i (i + 1) * u ≤ Rb s i (i + 1) n := by
  have hd : 0 < -Dm i (i + 1) := by linarith [(orient i).2]
  rw [lo, neg_le, Int.le_ediv_iff_mul_le hd]
  constructor <;> intro h <;> linarith

theorem ka_self (i : Fin 12) : ka i i = gc i := by
  obtain ⟨h1, h2, -, hb⟩ := prim i
  rw [ka, h1, h2]
  linear_combination (gc i) * hb

theorem Dm_self (i : Fin 12) : Dm i i = 0 := by
  obtain ⟨h1, h2, -, -⟩ := prim i
  rw [Dm, h1, h2]
  ring

theorem pot_par_self (s : Fin 25) (i : Fin 12) (n u : ℤ) (hd : (n - Cc s i) % gc i = 0) :
    pot (par s i (lev s i n) u) i = n := by
  rw [pot_par, ka_self, Dm_self, lev_mul s i n hd]
  ring

/-- From n = 5 on, the points of the interval [lo, hi] are the piece. -/
theorem par_piece (s : Fin 25) (i : Fin 12) (n u : ℤ) (hn : 5 ≤ n)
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
  have cc := certC_ok s i j e1 e2 e3
  simp only [certC] at cc
  by_contra hne
  have f3 : pot (par s i (lev s i n) u) i ≤ pot (par s i (lev s i n) u) j := by
    have := (ite01 (j < i)).2
    rw [hi']
    linarith [not_le.1 hne]
  exact farkas4 (par s i (lev s i n) u) (i - 1) i (i + 1) j _ _ 5 _ _ _ _ ⟨c1, c2, c3, c0⟩ cx cy cc
    (by rw [hi']; exact hh) (by rw [hi']; exact hk) f3 (by rw [hi']; exact hn)

/-- The class constants lie in [-8, 8]: a natural-number check. -/
def cbK : PLift ((allR 25 fun s => allR 12 fun i => Nat.ble (CW s i) 24 && Nat.ble 16 (Nat.add (CW s i) 8)) = true) :=
  ⟨by decide +kernel⟩

theorem Cbound (s : Fin 25) (j : Fin 12) : -8 ≤ Cc s j ∧ Cc s j ≤ 8 := by
  have h := (allR_iff _ _).1 ((allR_iff _ _).1 cbK.down s.val s.isLt) j.val j.isLt
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at h
  rw [C_W]
  omega

/-- The box that holds the sphere F = n. -/
noncomputable def Bx (n : ℤ) : Finset V :=
  Finset.Icc (-(1 * n + 8)) (1 * n + 8) ×ˢ
    (Finset.Icc (-(1 * n + 8)) (1 * n + 8) ×ˢ Finset.univ)

/-! Weighted pairs of facets whose gradients add up to a multiple of an axis direction. -/

def box_pairsK : PLift (1 * Ac 5 + 1 * Ac 6 = 11 ∧ 1 * Bc 5 + 1 * Bc 6 = 0 ∧
    1 * Ac 0 + 1 * Ac 11 = (-11) ∧ 1 * Bc 0 + 1 * Bc 11 = 0 ∧
    1 * Ac 9 + 1 * Ac 10 = 0 ∧ 1 * Bc 9 + 1 * Bc 10 = 11 ∧
    1 * Ac 3 + 1 * Ac 4 = 0 ∧ 1 * Bc 3 + 1 * Bc 4 = (-11)) :=
  ⟨by decide +kernel⟩

theorem box_pairs : 1 * Ac 5 + 1 * Ac 6 = 11 ∧ 1 * Bc 5 + 1 * Bc 6 = 0 ∧
    1 * Ac 0 + 1 * Ac 11 = (-11) ∧ 1 * Bc 0 + 1 * Bc 11 = 0 ∧
    1 * Ac 9 + 1 * Ac 10 = 0 ∧ 1 * Bc 9 + 1 * Bc 10 = 11 ∧
    1 * Ac 3 + 1 * Ac 4 = 0 ∧ 1 * Bc 3 + 1 * Bc 4 = (-11) := box_pairsK.down

/-- Each weighted pair of facets bounds one coordinate by F. -/
theorem coord_le (x y : ℤ) (s : Fin 25) :
    11 * x ≤ 2 * F (x, y, s) + 16 ∧
    11 * (-x) ≤ 2 * F (x, y, s) + 16 ∧
    11 * y ≤ 2 * F (x, y, s) + 16 ∧
    11 * (-y) ≤ 2 * F (x, y, s) + 16 := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := box_pairs
  have e0 : 1 * pot (x, y, s) 5 + 1 * pot (x, y, s) 6 =
      11 * x + 1 * Cc s 5 + 1 * Cc s 6 := by
    simp only [pot]; linear_combination x * p1 + y * p2
  have q0 := le_F (x, y, s) 5
  have r0 := le_F (x, y, s) 6
  have k0 := Cbound s 5
  have l0 := Cbound s 6
  have e1 : 1 * pot (x, y, s) 0 + 1 * pot (x, y, s) 11 =
      11 * (-x) + 1 * Cc s 0 + 1 * Cc s 11 := by
    simp only [pot]; linear_combination x * p3 + y * p4
  have q1 := le_F (x, y, s) 0
  have r1 := le_F (x, y, s) 11
  have k1 := Cbound s 0
  have l1 := Cbound s 11
  have e2 : 1 * pot (x, y, s) 9 + 1 * pot (x, y, s) 10 =
      11 * y + 1 * Cc s 9 + 1 * Cc s 10 := by
    simp only [pot]; linear_combination x * p5 + y * p6
  have q2 := le_F (x, y, s) 9
  have r2 := le_F (x, y, s) 10
  have k2 := Cbound s 9
  have l2 := Cbound s 10
  have e3 : 1 * pot (x, y, s) 3 + 1 * pot (x, y, s) 4 =
      11 * (-y) + 1 * Cc s 3 + 1 * Cc s 4 := by
    simp only [pot]; linear_combination x * p7 + y * p8
  have q3 := le_F (x, y, s) 3
  have r3 := le_F (x, y, s) 4
  have k3 := Cbound s 3
  have l3 := Cbound s 4
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem mem_Bx (v : V) (n : ℤ) (h : F v ≤ n) : v ∈ Bx n := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨b1, b2, b3, b4⟩ := coord_le x y s
  have h0 := F_nonneg (x, y, s)
  simp only [Bx, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true]
  omega

/-- The piece of the sphere F = n with class s and first maximal facet i. -/
noncomputable def PF (s : Fin 25) (i : Fin 12) (n : ℤ) : Finset V :=
  (Bx n).filter (fun v => v.2.2 = s ∧ F v = n ∧ fi v = i)

theorem piece_eq (s : Fin 25) (i : Fin 12) (n : ℤ) (hn : 5 ≤ n) :
    PF s i n = if (n - Cc s i) % gc i = 0 then
      (Finset.Icc (lo s i n) (hi s i n)).image (par s i (lev s i n)) else ∅ := by
  split_ifs with hd
  · ext v
    simp only [PF, Finset.mem_filter, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨-, hs, hv⟩
      obtain ⟨h1, h2⟩ := (piece_iff v i n).1 hv
      have hl : lev s i n = Ap i * v.1 + Bp i * v.2.1 := by
        rw [lev, ← h1, pot_lev, hs, Int.add_sub_cancel,
          Int.mul_ediv_cancel_left _ (ne_of_gt (prim i).2.2.1)]
      have hv' := par_inv v i
      rw [hs, ← hl] at hv'
      refine ⟨be i * v.1 - al i * v.2.1, ⟨?_, ?_⟩, hv'.symm⟩
      · rw [lo_le_iff, ← pot_le_iff, ← hv']
        exact h2 (i + 1)
      · rw [le_hi_iff, ← pot_le_iff, ← hv']
        exact h2 (i - 1)
    · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
      have hp := par_piece s i n u hn hd h1 h2
      have hv := (piece_iff (par s i (lev s i n) u) i n).2 ⟨pot_par_self s i n u hd, hp⟩
      exact ⟨mem_Bx _ n (le_of_eq hv.1), rfl, hv⟩
  · rw [PF]
    apply Finset.filter_false_of_mem
    rintro v - ⟨hs, hv⟩
    obtain ⟨h1, -⟩ := (piece_iff v i n).1 hv
    apply hd
    rw [← hs, ← h1, pot_lev, Int.add_sub_cancel, Int.mul_emod_right]

/-- The length of the piece (s, i) at level n, as an integer. -/
def inner (s : Fin 25) (i : Fin 12) (n : ℤ) : ℤ :=
  if (n - Cc s i) % gc i = 0 then hi s i n + 1 - lo s i n else 0

theorem card_piece (s : Fin 25) (i : Fin 12) (n : ℤ) (hn : 5 ≤ n) :
    (PF s i n).card = (inner s i n).toNat := by
  rw [piece_eq s i n hn, inner]
  split_ifs
  · rw [Finset.card_image_of_injective _ (par_inj s i _), Int.card_Icc]
  · rfl

/-- The number of points with F = n. -/
noncomputable def cnt (n : ℤ) : ℕ := Set.ncard {v : V | F v = n}

theorem cnt_eq_card (n : ℤ) : cnt n = ((Bx n).filter (fun v => F v = n)).card := by
  rw [cnt, ← Set.ncard_coe_finset]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, Finset.coe_filter]
  exact ⟨fun h => ⟨mem_Bx v n (le_of_eq h), h⟩, fun h => h.2⟩

theorem cnt_eq_sum (n : ℤ) : cnt n = ∑ p : Fin 25 × Fin 12, (PF p.1 p.2 n).card := by
  rw [cnt_eq_card, Finset.card_eq_sum_card_fiberwise (f := fun v => (v.2.2, fi v))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [PF, Finset.filter_filter]
  congr 1
  apply Finset.filter_congr
  intro v _
  constructor
  · rintro ⟨h1, h2⟩
    rw [← h2]
    exact ⟨rfl, h1, rfl⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2, by rw [h1, h3]⟩

/-- The closed form of the sphere size: the sum of the piece lengths. -/
def S (n : ℤ) : ℤ := ∑ p : Fin 25 × Fin 12, inner p.1 p.2 n

/-! Shifting n by 66 = gc i * Lq i moves each quotient of a piece length by an integer. -/

def LqV (k : ℕ) : ℕ := ctabN 10052170594590932350312770 7 k

def LqN (k : ℕ) : ℤ := (LqV k : ℤ)

def Lq (i : Fin 12) : ℤ := LqN i.val

def mhV (k : ℕ) : ℕ := ctabN 25921011345021975 5 k

def mhN (k : ℕ) : ℤ := (mhV k : ℤ) - 11

def mh (i : Fin 12) : ℤ := mhN i.val

def mkV (k : ℕ) : ℕ := ctabN 829472363040703200 5 k

def mkN (k : ℕ) : ℤ := (mkV k : ℤ) - 11

def mk (i : Fin 12) : ℤ := mkN i.val

def shift_okK : PLift (∀ i : Fin 12, (66 : ℤ) = gc i * Lq i ∧ 66 - ka i (i - 1) * Lq i = Dm i (i - 1) * mh i ∧ 66 - ka i (i + 1) * Lq i = (-Dm i (i + 1)) * mk i) :=
  ⟨by decide +kernel⟩

theorem shift_ok : ∀ i : Fin 12, (66 : ℤ) = gc i * Lq i ∧ 66 - ka i (i - 1) * Lq i = Dm i (i - 1) * mh i ∧ 66 - ka i (i + 1) * Lq i = (-Dm i (i + 1)) * mk i := shift_okK.down

theorem inner_shift (s : Fin 25) (i : Fin 12) (n : ℤ) :
    inner s i (n + 66) = inner s i n + (if (n - Cc s i) % gc i = 0 then mh i + mk i else 0) := by
  obtain ⟨e0, e1, e2⟩ := shift_ok i
  have hg := (prim i).2.2.1
  have hx : n + 66 - Cc s i = (n - Cc s i) + gc i * Lq i := by linear_combination e0
  have hm : (n + 66 - Cc s i) % gc i = (n - Cc s i) % gc i := by
    rw [hx, Int.add_mul_emod_self_left]
  have hl : lev s i (n + 66) = lev s i n + Lq i := by
    rw [lev, lev, hx, Int.add_mul_ediv_left _ _ (ne_of_gt hg)]
  have r1 : Rb s i (i - 1) (n + 66) = Rb s i (i - 1) n + Dm i (i - 1) * mh i := by
    rw [← e1]; simp only [Rb, hl]; ring
  have r2 : Rb s i (i + 1) (n + 66) = Rb s i (i + 1) n + (-Dm i (i + 1)) * mk i := by
    rw [← e2]; simp only [Rb, hl]; ring
  rw [inner, inner, hm]
  split_ifs
  · simp only [hi, lo, r1, r2]
    rw [Int.add_mul_ediv_left _ _ (ne_of_gt (orient i).1),
      Int.add_mul_ediv_left _ _ (ne_of_gt (show 0 < -Dm i (i + 1) by linarith [(orient i).2]))]
    ring
  · ring

/-- The growth of S over one period. -/
def Gs (n : ℤ) : ℤ :=
  ∑ q : Fin 25 × Fin 12, (if (n - Cc q.1 q.2) % gc q.2 = 0 then mh q.2 + mk q.2 else 0)

theorem S_shift (n : ℤ) : S (n + 66) = S n + Gs n := by
  simp only [S, Gs, inner_shift, Finset.sum_add_distrib]

theorem Gs_periodic (x q : ℤ) : Gs (x + 66 * q) = Gs x := by
  simp only [Gs]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have e : x + 66 * q - Cc r.1 r.2 = (x - Cc r.1 r.2) + gc r.2 * (Lq r.2 * q) := by
    linear_combination q * (shift_ok r.2).1
  rw [e, Int.add_mul_emod_self_left]

/-! ## The period in natural numbers

On the line of facet i a piece length is (uh i c + vh)/dh i + (uk i c + vk)/dk i + 1 at level c. From
the window start, n = 5 + r with r < 66: the level is QQ - 3 + tauN with tauN = (PP + r) / gc i, on
the levels with gc i ∣ PP + r, and the two numerators plus dh i WH, dk i WK are the natural numbers
numH, numK (`piece_facts`, `inner_nat`). -/

def uhPV (k : ℕ) : ℕ := ctabN 2236962 2 k

def uhMV (k : ℕ) : ℕ := ctabN 34905131040 3 k

def ukPV (k : ℕ) : ℕ := ctabN 8947848 2 k

def ukMV (k : ℕ) : ℕ := ctabN 4363141380 3 k

def dhV (k : ℕ) : ℕ := ctabN 877933384250961675 5 k

def dkV (k : ℕ) : ℕ := ctabN 423752185466446200 5 k

def mhkV (k : ℕ) : ℕ := ctabN 4095 1 k

def uh (i : Fin 12) : ℤ := (uhPV i.val : ℤ) - uhMV i.val

def uk (i : Fin 12) : ℤ := (ukPV i.val : ℤ) - ukMV i.val

def dh (i : Fin 12) : ℤ := dhV i.val

def dk (i : Fin 12) : ℤ := dkV i.val

def tab_facetK : PLift (∀ i : Fin 12, uh i = gc i - ka i (i - 1) ∧ dh i = Dm i (i - 1) ∧ uk i = gc i - ka i (i + 1) ∧ dk i = -Dm i (i + 1) ∧ (mhkV i.val : ℤ) = mh i + mk i) :=
  ⟨by decide +kernel⟩

theorem tab_facet : ∀ i : Fin 12, uh i = gc i - ka i (i - 1) ∧ dh i = Dm i (i - 1) ∧ uk i = gc i - ka i (i + 1) ∧ dk i = -Dm i (i + 1) ∧ (mhkV i.val : ℤ) = mh i + mk i := tab_facetK.down

def PP (s i : ℕ) : ℕ := ctabN 0 1 (Nat.add i (Nat.mul 12 s))

def QQ (s i : ℕ) : ℕ := ctabN 9051525705918461612167332102471296323741956981122995305334752881100806892405979308110669958849252408143179212757062666421641716979649941603770610966851585521433239984529953184674336615452373878676395087319918301365238661654457180834140649937096108837601941459050168384408180700404057772267625327247368076831545666241449521380517579033521771386614915802426402794925836323890107957608181538547192600747689154021688298888321481314809388936497804955850950 5 (Nat.add i (Nat.mul 12 s))

def AH (s i : ℕ) : ℕ := ctabN 3600038633035751826802421595374672692380863256788180686450804507078892772305941309356599416629409368478893190154991791484640320262863577596301749671496080487393196548268725959876881385609863683926603753609480929888651171982781118048617553103667928103420621167395847011806728869624439164083284613408894096415402561275290797554338397092782312592960912393502128824482620698796502181263479195635245441716959243309985662210431928695643978032070454992377191 5 (Nat.add i (Nat.mul 12 s))

def AK (s i : ℕ) : ℕ := ctabN 10012607448130684632317298938533174970684713120964010899376146030712985413972617665321856632665084539282236004255879075128718613806717111659849167806372281953660932061896836356847640295442138660291225785780459235518382277013821534967275275652779329517190339076797234871509112533104900693985345059777458710160933912341599934607991264306931090700664718344371336714885584126916912002449611791080296390712426114956687357751178835516269239971600119354406092 5 (Nat.add i (Nat.mul 12 s))

def WH (s i : ℕ) : ℕ := ctabN 12964502178925745465984513096515809091742551546857187801027756476640354265466722431650978764341478714154684463185403991851470003382866261509235753696665895467686212554796518714954647693687520750817858131232286757442185448977851181344427340879527520595289060275325497223845388814723870867072096906133316215695328908010775726986130161111384683123091216197988958400 4 (Nat.add i (Nat.mul 12 s))

def WK (s i : ℕ) : ℕ := ctabN 810281386182858612785468286631663883644080183720485810421233288193501687409532972808043335845246114947924264582590450769297875030763550387062495944534625561345752017195923278790944634923871166703225477966301735020781794199528104296537775137871566832559665387918675754741997619988411076532032752302326410248792909040250618180212714096567540945584294194783718412 4 (Nat.add i (Nat.mul 12 s))

/-- The constants of every piece at the window start, a natural-number check. -/
noncomputable def pieceOK : Bool :=
  allR 25 fun s => allR 12 fun i =>
    Nat.blt (PP s i) (gcV i) &&
    Nat.beq (Nat.add 21 (Nat.mul (gcV i) 3)) (Nat.add (Nat.add (Nat.mul (gcV i) (QQ s i)) (PP s i)) (CW s i)) &&
    Nat.beq (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (AH s i) (Nat.mul (uhMV i) (QQ s i))) (Nat.mul (uhPV i) 3)) (CW s (prevF i))) (ehV i)) (Nat.mul (uhMV i) (LqV i)))
      (Nat.add (Nat.add (Nat.add (Nat.mul (uhPV i) (QQ s i)) (Nat.mul (uhMV i) 3)) (CW s i)) (Nat.mul (dhV i) (WH s i))) &&
    Nat.beq (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (AK s i) (Nat.mul (ukMV i) (QQ s i))) (Nat.mul (ukPV i) 3)) (CW s (nextF i))) (ekV i)) (Nat.mul (ukMV i) (LqV i)))
      (Nat.add (Nat.add (Nat.add (Nat.mul (ukPV i) (QQ s i)) (Nat.mul (ukMV i) 3)) (CW s i)) (Nat.mul (dkV i) (WK s i)))

def pieceOK_eqK : PLift (pieceOK = true) :=
  ⟨by decide +kernel⟩

theorem pieceOK_eq : pieceOK = true := pieceOK_eqK.down

theorem piece_facts (s : Fin 25) (i : Fin 12) :
    PP s.val i.val < gcV i.val ∧
    (5 : ℤ) - Cc s i = gc i * ((QQ s.val i.val : ℤ) - 3) + PP s.val i.val ∧
    (AH s.val i.val : ℤ) = uh i * ((QQ s.val i.val : ℤ) - 3) +
      (Cc s i - Cc s (i - 1) - (if i - 1 < i then 1 else 0)) + dh i * WH s.val i.val -
      (uhMV i.val : ℤ) * LqV i.val ∧
    (AK s.val i.val : ℤ) = uk i * ((QQ s.val i.val : ℤ) - 3) +
      (Cc s i - Cc s (i + 1) - (if i + 1 < i then 1 else 0)) + dk i * WK s.val i.val -
      (ukMV i.val : ℤ) * LqV i.val := by
  have h := (allR_iff _ _).1 ((allR_iff _ _).1 pieceOK_eq s.val s.isLt) i.val i.isLt
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Nat.add_eq, Nat.mul_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  obtain ⟨a1, a2⟩ := fin_prev i
  obtain ⟨b1, b2⟩ := fin_next i
  have c2 := congrArg (Nat.cast : ℕ → ℤ) h2
  have c3 := congrArg (Nat.cast : ℕ → ℤ) h3
  have c4 := congrArg (Nat.cast : ℕ → ℤ) h4
  push_cast at c2 c3 c4
  refine ⟨h1, ?_, ?_, ?_⟩
  · rw [C_W, show gc i = ((gcV i.val : ℕ) : ℤ) from rfl]
    linear_combination c2
  · rw [a2, C_W, C_W, a1, show uh i = (uhPV i.val : ℤ) - uhMV i.val from rfl,
      show dh i = ((dhV i.val : ℕ) : ℤ) from rfl]
    linear_combination c3
  · rw [b2, C_W, C_W, b1, show uk i = (ukPV i.val : ℤ) - ukMV i.val from rfl,
      show dk i = ((dkV i.val : ℕ) : ℤ) from rfl]
    linear_combination c4

/-- Piece (s, i) at n = 5 + r: the level step, whether the level has points, the two numerators
shifted by WH and WK, and the length plus WH + WK. -/
def tauN (s i r : ℕ) : ℕ := Nat.div (Nat.add (PP s i) r) (gcV i)

def divN (s i r : ℕ) : Bool := Nat.beq (Nat.mod (Nat.add (PP s i) r) (gcV i)) 0

def numH (s i r : ℕ) : ℕ :=
  Nat.add (Nat.add (AH s i) (Nat.mul (uhPV i) (tauN s i r))) (Nat.mul (uhMV i) (Nat.sub (LqV i) (tauN s i r)))

def numK (s i r : ℕ) : ℕ :=
  Nat.add (Nat.add (AK s i) (Nat.mul (ukPV i) (tauN s i r))) (Nat.mul (ukMV i) (Nat.sub (LqV i) (tauN s i r)))

def lenN (s i r : ℕ) : ℕ := Nat.add (Nat.add (Nat.div (numH s i r) (dhV i)) (Nat.div (numK s i r) (dkV i))) 1

def wN (s i : ℕ) : ℕ := Nat.add (WH s i) (WK s i)

/-- The length of piece (s, i) at 5 + r from its natural-number form. -/
def innerZ (s i r : ℕ) : ℤ := if divN s i r = true then (lenN s i r : ℤ) - (wN s i : ℤ) else 0

theorem ediv_shift (X : ℤ) (N W d : ℕ) (hd : 0 < d) (h : X + d * W = N) :
    X / d = ((N / d : ℕ) : ℤ) - W := by
  rw [Int.natCast_ediv, show X = (N : ℤ) + (-(W : ℤ)) * d by linear_combination h,
    Int.add_mul_ediv_right _ _ (by exact_mod_cast hd.ne')]
  ring

theorem div_nat (s : Fin 25) (i : Fin 12) (r : ℕ) :
    ((5 : ℤ) + r - Cc s i) % gc i = 0 ↔ divN s.val i.val r = true := by
  obtain ⟨-, hQ, -, -⟩ := piece_facts s i
  rw [show (5 : ℤ) + r - Cc s i = ((PP s.val i.val + r : ℕ) : ℤ) + gc i * ((QQ s.val i.val : ℤ) - 3) by
    push_cast; linear_combination hQ, Int.add_mul_emod_self_left]
  simp only [divN, Nat.beq_eq, Nat.add_eq, nmod]
  rw [show gc i = ((gcV i.val : ℕ) : ℤ) from rfl, ← Int.natCast_emod, Nat.cast_eq_zero]

theorem inner_nat (s : Fin 25) (i : Fin 12) (r : ℕ) (hr : r < 66) :
    inner s i ((5 : ℤ) + r) = innerZ s.val i.val r := by
  obtain ⟨hP, hQ, hAh, hAk⟩ := piece_facts s i
  obtain ⟨f1, f2, f3, f4, -⟩ := tab_facet i
  obtain ⟨o1, o2⟩ := orient i
  have hL : (66 : ℤ) = gc i * Lq i := (shift_ok i).1
  rw [inner, innerZ]
  by_cases hd : divN s.val i.val r = true
  · rw [if_pos ((div_nat s i r).2 hd), if_pos hd]
    have hg0 : 0 < gcV i.val := by
      have := (prim i).2.2.1
      rw [show gc i = ((gcV i.val : ℕ) : ℤ) from rfl] at this
      exact_mod_cast this
    have hd' : (PP s.val i.val + r) % gcV i.val = 0 := by
      simpa only [divN, Nat.beq_eq, Nat.add_eq, nmod] using hd
    have hτ : tauN s.val i.val r ≤ LqV i.val := by
      have h2 : 66 = gcV i.val * LqV i.val := by
        rw [show gc i = ((gcV i.val : ℕ) : ℤ) from rfl, show Lq i = ((LqV i.val : ℕ) : ℤ) from rfl] at hL
        exact_mod_cast hL
      simp only [tauN, Nat.add_eq, ndiv]
      apply Nat.lt_succ_iff.1
      rw [Nat.div_lt_iff_lt_mul hg0, Nat.succ_eq_add_one]
      nlinarith
    have hτg : ((PP s.val i.val : ℕ) : ℤ) + r = gc i * (tauN s.val i.val r : ℤ) := by
      have := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd')
      simp only [tauN, Nat.add_eq, ndiv]
      rw [show gc i = ((gcV i.val : ℕ) : ℤ) from rfl]
      exact_mod_cast this.symm
    have hl : lev s i ((5 : ℤ) + r) = ((QQ s.val i.val : ℤ) - 3) + tauN s.val i.val r := by
      rw [lev, show (5 : ℤ) + r - Cc s i = gc i * (((QQ s.val i.val : ℤ) - 3) + tauN s.val i.val r) by
        linear_combination hQ + hτg, Int.mul_ediv_cancel_left _ (ne_of_gt (prim i).2.2.1)]
    have hka : ka i (i - 1) = gc i - uh i := by linarith
    have hkb : ka i (i + 1) = gc i - uk i := by linarith
    have kh : Rb s i (i - 1) ((5 : ℤ) + r) + (dhV i.val : ℤ) * (WH s.val i.val : ℤ) =
        (numH s.val i.val r : ℤ) := by
      simp only [numH, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
      push_cast [Nat.cast_sub hτ]
      rw [Rb, hl, hka]
      simp only [uh, dh] at hAh ⊢
      linear_combination hQ + hτg - hAh
    have kk : Rb s i (i + 1) ((5 : ℤ) + r) + (dkV i.val : ℤ) * (WK s.val i.val : ℤ) =
        (numK s.val i.val r : ℤ) := by
      simp only [numK, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
      push_cast [Nat.cast_sub hτ]
      rw [Rb, hl, hkb]
      simp only [uk, dk] at hAk ⊢
      linear_combination hQ + hτg - hAk
    have dh0 : 0 < dhV i.val := by
      have : (0 : ℤ) < dhV i.val := by rw [show ((dhV i.val : ℕ) : ℤ) = dh i from rfl, f2]; exact o1
      exact_mod_cast this
    have dk0 : 0 < dkV i.val := by
      have : (0 : ℤ) < dkV i.val := by rw [show ((dkV i.val : ℕ) : ℤ) = dk i from rfl, f4]; linarith
      exact_mod_cast this
    rw [hi, lo, ← f2, ← f4, show dh i = ((dhV i.val : ℕ) : ℤ) from rfl,
      show dk i = ((dkV i.val : ℕ) : ℤ) from rfl, ediv_shift _ _ _ _ dh0 kh, ediv_shift _ _ _ _ dk0 kk]
    simp only [lenN, wN, Nat.add_eq, ndiv]
    push_cast
    ring
  · rw [if_neg (fun h => hd ((div_nat s i r).1 h)), if_neg hd]

def dtabV (k : ℕ) : ℕ := ctabN 17436926379266438840255395389543590829668891808472931996530083238838683051660950 8 k

def tblV (k : ℕ) : ℕ := ctabN 17434191216702018679206876952331522364343238186106155941931470832023162061589510 8 k

def initV (k : ℕ) : ℕ := ctabN 1 1 k

/-- The step of the closed form at residue t mod 33. -/
def dv (t : ℕ) : ℕ := dtabV (t % 33)

/-- The sequence in closed form: b(n + 33) = b(n) + dv (n - 1) for n ≥ 1. -/
def b (n : ℕ) : ℕ :=
  if n < 1 then initV n else dv (n - 1) * ((n - 1) / 33) + tblV ((n - 1) % 33)

theorem b_step (n : ℕ) (hn : 1 ≤ n) : b (n + 33) = b n + dv (n - 1) := by
  rw [b, b, if_neg (show ¬ (n + 33 < 1) by omega), if_neg (show ¬ (n < 1) by omega),
    show n + 33 - 1 = n - 1 + 33 by omega, dv, dv, Nat.add_mod_right,
    Nat.add_div_right _ (by norm_num : 0 < 33)]
  ring

theorem b_shift (n : ℕ) (hn : 1 ≤ n) : b (n + 66) = b n + 2 * dv (n - 1) := by
  rw [b, b, if_neg (show ¬ (n + 66 < 1) by omega), if_neg (show ¬ (n < 1) by omega),
    show n + 66 - 1 = n - 1 + 33 * 2 by omega, dv, dv, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 33)]
  ring

/-- b on the residue class of 1 + j mod 33. -/
theorem b_res (k j : ℕ) (hj : j < 33) : b (33 * k + (1 + j)) = dv j * k + tblV j := by
  rw [b, if_neg (show ¬ (33 * k + (1 + j) < 1) by omega),
    show 33 * k + (1 + j) - 1 = j + 33 * k by omega, dv, dv, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 33), Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt hj]
  ring

/-- The window at n = 5 + r: every piece length is nonnegative, the closed form agrees with b, and
the growth over 66 terms agrees with the steps. -/
noncomputable def periodR (r : ℕ) : Bool :=
  (allR 25 fun s => allR 12 fun i => !divN s i r || Nat.ble (wN s i) (lenN s i r)) &&
    Nat.beq (sumR 25 fun s => sumR 12 fun i => cond (divN s i r) (Nat.sub (lenN s i r) (wN s i)) 0)
      (b (Nat.add 5 r)) &&
    Nat.beq (sumR 25 fun s => sumR 12 fun i => cond (divN s i r) (mhkV i) 0)
      (Nat.mul 2 (dv (Nat.add 4 r)))

/-! The window n = 5, ..., 70, checked by the kernel in pieces of consecutive levels. -/

def periodK0 : PLift (allI 0 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK1 : PLift (allI 5 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK2 : PLift (allI 10 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK3 : PLift (allI 15 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK4 : PLift (allI 20 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK5 : PLift (allI 25 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK6 : PLift (allI 30 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK7 : PLift (allI 35 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK8 : PLift (allI 40 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK9 : PLift (allI 45 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK10 : PLift (allI 50 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK11 : PLift (allI 55 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK12 : PLift (allI 60 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK13 : PLift (allI 65 1 periodR = true) :=
  ⟨by decide +kernel⟩

theorem period_facts (r : ℕ) (hr : r < 66) :
    (∀ s, s < 25 → ∀ i, i < 12 → divN s i r = true → wN s i ≤ lenN s i r) ∧
    (sumR 25 fun s => sumR 12 fun i => cond (divN s i r) (lenN s i r - wN s i) 0) = b (5 + r) ∧
    (sumR 25 fun s => sumR 12 fun i => cond (divN s i r) (mhkV i) 0) = 2 * dv (4 + r) := by
  have h : periodR r = true := by
    rcases (show r < 5 ∨ (5 ≤ r ∧ r < 10) ∨ (10 ≤ r ∧ r < 15) ∨ (15 ≤ r ∧ r < 20) ∨ (20 ≤ r ∧ r < 25) ∨ (25 ≤ r ∧ r < 30) ∨ (30 ≤ r ∧ r < 35) ∨ (35 ≤ r ∧ r < 40) ∨ (40 ≤ r ∧ r < 45) ∨ (45 ≤ r ∧ r < 50) ∨ (50 ≤ r ∧ r < 55) ∨ (55 ≤ r ∧ r < 60) ∨ (60 ≤ r ∧ r < 65) ∨ 65 ≤ r by omega) with h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact allI_get _ _ _ periodK0.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK1.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK2.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK3.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK4.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK5.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK6.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK7.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK8.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK9.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK10.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK11.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK12.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK13.down r (by omega) (by omega)
  simp only [periodR, Bool.and_eq_true, Nat.beq_eq, Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun s hs i hi hd => ?_, h2, h3⟩
  have h4 := (allR_iff _ _).1 ((allR_iff _ _).1 h1 s hs) i hi
  rw [hd] at h4
  simpa using h4

theorem innerZ_eq (s i r : ℕ) (hs : s < 25) (hi : i < 12) (hr : r < 66) :
    innerZ s i r = ((cond (divN s i r) (lenN s i r - wN s i) 0 : ℕ) : ℤ) := by
  rw [innerZ]
  cases hd : divN s i r
  · simp
  · rw [if_pos rfl, cond_true, Nat.cast_sub ((period_facts r hr).1 s hs i hi hd)]

theorem sumR2 (f : ℕ → ℕ → ℕ) :
    ((sumR 25 fun s => sumR 12 fun i => f s i : ℕ) : ℤ) = ∑ q : Fin 25 × Fin 12, (f q.1.val q.2.val : ℤ) := by
  rw [Fintype.sum_prod_type, sumR_eq, Nat.cast_sum,
    ← Fin.sum_univ_eq_sum_range (fun s => ((sumR 12 fun i => f s i : ℕ) : ℤ)) 25]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [sumR_eq, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range (fun i => (f s.val i : ℤ)) 12]

theorem S_window (r : ℕ) (hr : r < 66) : S ((5 : ℤ) + r) = b (5 + r) := by
  have h := congrArg (Nat.cast : ℕ → ℤ) (period_facts r hr).2.1
  rw [sumR2] at h
  rw [← h, S]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [inner_nat q.1 q.2 r hr, innerZ_eq _ _ _ q.1.isLt q.2.isLt hr]

theorem Gs_window (r : ℕ) (hr : r < 66) : Gs ((5 : ℤ) + r) = ((2 * dv (4 + r) : ℕ) : ℤ) := by
  have h := congrArg (Nat.cast : ℕ → ℤ) (period_facts r hr).2.2
  rw [sumR2] at h
  rw [← h, Gs]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rcases Bool.eq_false_or_eq_true (divN q.1.val q.2.val r) with hd | hd
  · rw [if_pos ((div_nat q.1 q.2 r).2 hd), hd, cond_true, (tab_facet q.2).2.2.2.2]
  · rw [if_neg (fun h' => by
      have := (div_nat q.1 q.2 r).1 h'
      rw [hd] at this
      exact Bool.noConfusion this), hd]
    rfl

/-- Every piece length is nonnegative from n = 5 on: checked on one period, then shifted. -/
theorem inner_nonneg (s : Fin 25) (i : Fin 12) (n : ℤ) (hn : 5 ≤ n) : 0 ≤ inner s i n := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 5 + t := ⟨(n - 5).toNat, by omega⟩
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ht : t < 66
    · rw [inner_nat s i t ht, innerZ_eq _ _ _ s.isLt i.isLt ht]
      exact Nat.cast_nonneg _
    · have := ih (t - 66) (by omega) (by omega)
      have e : (5 : ℤ) + t = (5 + (t - 66 : ℕ)) + 66 := by
        push_cast [Nat.cast_sub (by omega : 66 ≤ t)]; ring
      rw [e, inner_shift]
      have hpos : 0 ≤ mh i + mk i := by
        rw [← (tab_facet i).2.2.2.2]
        exact Nat.cast_nonneg _
      split_ifs <;> linarith

theorem cnt_eq_S (n : ℤ) (hn : 5 ≤ n) : (cnt n : ℤ) = S n := by
  rw [cnt_eq_sum, S, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [card_piece p.1 p.2 n hn]
  exact Int.toNat_of_nonneg (inner_nonneg p.1 p.2 n hn)

/-- The growth of b over 66 terms is that of S, from the window by periodicity. -/
theorem grow (n : ℕ) (hn : 5 ≤ n) : (2 : ℤ) * (dv (n - 1) : ℤ) = Gs n := by
  have hr : (n - 5) % 66 < 66 := Nat.mod_lt _ (by norm_num)
  have e1 : (n : ℤ) = ((5 : ℤ) + (((n - 5) % 66 : ℕ) : ℤ)) + 66 * (((n - 5) / 66 : ℕ) : ℤ) := by
    omega
  have e2 : dv (n - 1) = dv (4 + (n - 5) % 66) := by
    simp only [dv]
    congr 1
    omega
  rw [e1, Gs_periodic, Gs_window _ hr, e2]
  push_cast
  ring

theorem S_eq_b (n : ℕ) (hn : 5 ≤ n) : S n = b n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 71
    · obtain ⟨r, rfl⟩ : ∃ r, n = 5 + r := ⟨n - 5, by omega⟩
      push_cast
      exact S_window r (by omega)
    · have h1 := ih (n - 66) (by omega) (by omega)
      have h2 := S_shift ((n - 66 : ℕ) : ℤ)
      have h3 := b_shift (n - 66) (by omega)
      have h4 := grow (n - 66) (by omega)
      rw [show n - 66 + 66 = n by omega] at h3
      rw [show ((n - 66 : ℕ) : ℤ) + 66 = n by omega] at h2
      rw [h2, h1, h3]
      push_cast
      linarith

/-! ## The small spheres

The points with F ≤ 4 lie in the box -2 ≤ x ≤ 2, -2 ≤ y ≤ 2 (`small_box`). In natural-number
coordinates a = x + 2, b = y + 2 every potential is PtN - NtN (`pot_box`), so F is their largest
difference FN (`F_FN`), and the kernel counts the box points on each level (`smallOK`). -/

theorem small_box (x y : ℤ) (s : Fin 25) (h : F (x, y, s) ≤ 4) :
    -2 ≤ x ∧ x ≤ 2 ∧ -2 ≤ y ∧ y ≤ 2 := by
  obtain ⟨b1, b2, b3, b4⟩ := coord_le x y s
  omega

/-- Potential i at the box point ((a : ℤ) - 2, (b : ℤ) - 2, s) is PtN i a b s - NtN i a b. -/
def PtN (i a b s : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.mul (AW i) a) 64) (Nat.mul (BW i) b)) (CW s i)

def NtN (i a b : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.mul (AW i) 2) (Nat.mul (BW i) 2)) 16) (Nat.add (Nat.mul 16 a) (Nat.mul 16 b))

theorem pot_box (a b : ℕ) (s : Fin 25) (i : Fin 12) :
    pot ((a : ℤ) - 2, (b : ℤ) - 2, s) i = (PtN i.val a b s.val : ℤ) - NtN i.val a b := by
  simp only [pot, PtN, NtN, A_W, B_W, C_W, Nat.add_eq, Nat.mul_eq]
  push_cast
  ring

/-- F at the box point (a, b, s), in natural numbers. -/
noncomputable def FN (a b s : ℕ) : ℕ := maxR 12 fun i => Nat.sub (PtN i a b s) (NtN i a b)

theorem F_FN (a b : ℕ) (s : Fin 25) : F ((a : ℤ) - 2, (b : ℤ) - 2, s) = (FN a b s.val : ℤ) := by
  have h0 := F_nonneg ((a : ℤ) - 2, (b : ℤ) - 2, s)
  simp only [FN, Nat.sub_eq]
  apply le_antisymm
  · obtain ⟨k, hk⟩ := F_attained ((a : ℤ) - 2, (b : ℤ) - 2, s)
    have h1 := pot_box a b s k
    have h2 := le_maxR 12 (fun i => PtN i a b s.val - NtN i a b) k.val k.isLt
    omega
  · have h3 : (maxR 12 fun i => PtN i a b s.val - NtN i a b) ≤
        (F ((a : ℤ) - 2, (b : ℤ) - 2, s)).toNat := by
      apply maxR_le
      intro k hk
      have h1 : pot ((a : ℤ) - 2, (b : ℤ) - 2, s) ⟨k, hk⟩ = (PtN k a b s.val : ℤ) - NtN k a b :=
        pot_box a b s ⟨k, hk⟩
      have h2 := le_F ((a : ℤ) - 2, (b : ℤ) - 2, s) ⟨k, hk⟩
      omega
    omega

/-- The number of box points with FN = f. -/
noncomputable def cntB (f : ℕ) : ℕ :=
  sumR 5 fun a => sumR 5 fun b => sumR 25 fun s => cond (Nat.beq (FN a b s) f) 1 0

/-- The small sphere f agrees with b. -/
noncomputable def smallR (f : ℕ) : Bool := Nat.beq (cntB f) (b f)

/-! The small spheres 0 .. 4, checked by the kernel in pieces of consecutive levels. -/

def smallK0 : PLift (allI 0 5 smallR = true) :=
  ⟨by decide +kernel⟩

theorem small_eq (n : ℕ) (h1 : 0 ≤ n) (h2 : n < 5) : cntB n = b n := by
  have h : smallR n = true := by
    exact allI_get _ _ _ smallK0.down n (by omega) (by omega)
  simpa only [smallR, Nat.beq_eq] using h

/-- The box points by natural-number coordinates. -/
def ib (q : ℕ × ℕ × Fin 25) : V := ((q.1 : ℤ) - 2, (q.2.1 : ℤ) - 2, q.2.2)

theorem ib_inj : Function.Injective ib := by
  rintro ⟨a, b, s⟩ ⟨a', b', s'⟩ h
  simp only [ib, Prod.mk.injEq] at h
  obtain ⟨h1, h2, rfl⟩ := h
  have e1 : a = a' := by omega
  have e2 : b = b' := by omega
  rw [e1, e2]

theorem cnt_small (f : ℕ) (hf : f ≤ 4) : cnt f = cntB f := by
  have hs : {v : V | F v = (f : ℤ)} = ↑(((Finset.range 5 ×ˢ (Finset.range 5 ×ˢ Finset.univ)).filter
      (fun q : ℕ × ℕ × Fin 25 => FN q.1 q.2.1 q.2.2.val = f)).image ib) := by
    ext ⟨x, y, s⟩
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_filter, Set.mem_image, Finset.mem_product,
      Finset.mem_range, Finset.mem_univ, and_true, Prod.exists]
    constructor
    · intro h
      obtain ⟨hx1, hx2, hy1, hy2⟩ := small_box x y s (by omega)
      refine ⟨(x + 2).toNat, (y + 2).toNat, s, ⟨⟨by omega, by omega⟩, ?_⟩, ?_⟩
      · have e := F_FN (x + 2).toNat (y + 2).toNat s
        rw [show (((x + 2).toNat : ℕ) : ℤ) - 2 = x by omega,
          show (((y + 2).toNat : ℕ) : ℤ) - 2 = y by omega, h] at e
        exact_mod_cast e.symm
      · simp only [ib, Prod.mk.injEq]
        exact ⟨by omega, by omega, by trivial⟩
    · rintro ⟨a, b, s', ⟨-, hF⟩, he⟩
      rw [← he, ib, F_FN, hF]
  rw [cnt, hs, Set.ncard_coe_finset, Finset.card_image_of_injective _ ib_inj, Finset.card_filter,
    Finset.sum_product, cntB, sumR_eq]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_product, sumR_eq]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [sumR_eq, ← Fin.sum_univ_eq_sum_range (fun s => cond (Nat.beq (FN a b s) f) 1 0) 25]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  dsimp only
  cases h : Nat.beq (FN a b s.val) f
  · rw [if_neg (Nat.ne_of_beq_eq_false h)]
    rfl
  · rw [if_pos (Nat.eq_of_beq_eq_true h)]
    rfl

/-! ## The coordination sequence

`a n` counts the level set F = n (`a_eq_cnt`, from `dist_eq`). The terms below 5 are counted in the
box, those from 5 on are S(n), and both agree with the closed form b (`a_eq_b`). The step from n to
n + 33, the closed form per residue (`a_closed`), the controls, the recurrence and the g.f. follow,
their base cases checked by the kernel on b. -/

/-- The sphere of radius n in the graph is the level set F = n. -/
theorem a_eq_cnt (n : ℕ) : a n = cnt n := by
  rw [a, cnt]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, dist_eq]
  have := F_nonneg v
  omega

theorem a_eq_S (n : ℕ) (hn : 5 ≤ n) : (a n : ℤ) = S n := by
  rw [a_eq_cnt]
  exact cnt_eq_S n (by exact_mod_cast hn)

/-- The coordination sequence in closed form. -/
theorem a_eq_b (n : ℕ) : a n = b n := by
  rcases (show n < 5 ∨ 5 ≤ n by omega) with h | h
  · rw [a_eq_cnt, cnt_small _ (by omega)]
    exact small_eq n (by omega) h
  · have h1 := a_eq_S n h
    rw [S_eq_b n h] at h1
    exact_mod_cast h1

def dconst_baseK : PLift (∀ r : ℕ, r < 33 → dtabV r = 150) :=
  ⟨by decide +kernel⟩

theorem dconst_base : ∀ r : ℕ, r < 33 → dtabV r = 150 := dconst_baseK.down

theorem dv_const : ∀ t : ℕ, dv t = 150 := by
  intro t
  rw [dv]
  exact dconst_base _ (Nat.mod_lt _ (by norm_num))

/-- The step a(n + 33) = a(n) + 150 for n ≥ 1. -/
theorem a_step (n : ℕ) (hn : 1 ≤ n) : a (n + 33) = a n + 150 := by
  rw [a_eq_b, a_eq_b, b_step n hn, dv_const]

/-! The steps and the values on one period, by the kernel in pieces of 8 residues, and the closed form
per residue on each piece. -/

def closedK0 : PLift (dv 0 = 150 ∧ tblV 0 = 6 ∧ dv 1 = 150 ∧ tblV 1 = 12 ∧ dv 2 = 150 ∧ tblV 2 = 12 ∧ dv 3 = 150 ∧ tblV 3 = 18 ∧ dv 4 = 150 ∧ tblV 4 = 18 ∧ dv 5 = 150 ∧ tblV 5 = 30 ∧ dv 6 = 150 ∧ tblV 6 = 36 ∧ dv 7 = 150 ∧ tblV 7 = 36) :=
  ⟨by decide +kernel⟩

def closedK1 : PLift (dv 8 = 150 ∧ tblV 8 = 36 ∧ dv 9 = 150 ∧ tblV 9 = 48 ∧ dv 10 = 150 ∧ tblV 10 = 48 ∧ dv 11 = 150 ∧ tblV 11 = 54 ∧ dv 12 = 150 ∧ tblV 12 = 66 ∧ dv 13 = 150 ∧ tblV 13 = 60 ∧ dv 14 = 150 ∧ tblV 14 = 66 ∧ dv 15 = 150 ∧ tblV 15 = 72) :=
  ⟨by decide +kernel⟩

def closedK2 : PLift (dv 16 = 150 ∧ tblV 16 = 78 ∧ dv 17 = 150 ∧ tblV 17 = 84 ∧ dv 18 = 150 ∧ tblV 18 = 90 ∧ dv 19 = 150 ∧ tblV 19 = 84 ∧ dv 20 = 150 ∧ tblV 20 = 96 ∧ dv 21 = 150 ∧ tblV 21 = 102 ∧ dv 22 = 150 ∧ tblV 22 = 102 ∧ dv 23 = 150 ∧ tblV 23 = 114) :=
  ⟨by decide +kernel⟩

def closedK3 : PLift (dv 24 = 150 ∧ tblV 24 = 114 ∧ dv 25 = 150 ∧ tblV 25 = 114 ∧ dv 26 = 150 ∧ tblV 26 = 120 ∧ dv 27 = 150 ∧ tblV 27 = 132 ∧ dv 28 = 150 ∧ tblV 28 = 132 ∧ dv 29 = 150 ∧ tblV 29 = 138 ∧ dv 30 = 150 ∧ tblV 30 = 138 ∧ dv 31 = 150 ∧ tblV 31 = 144) :=
  ⟨by decide +kernel⟩

def closedK4 : PLift (dv 32 = 150 ∧ tblV 32 = 150) :=
  ⟨by decide +kernel⟩

theorem a_closed0 (k : ℕ) :
    a (33 * k + 1) = 150 * k + 6 ∧
    a (33 * k + 2) = 150 * k + 12 ∧
    a (33 * k + 3) = 150 * k + 12 ∧
    a (33 * k + 4) = 150 * k + 18 ∧
    a (33 * k + 5) = 150 * k + 18 ∧
    a (33 * k + 6) = 150 * k + 30 ∧
    a (33 * k + 7) = 150 * k + 36 ∧
    a (33 * k + 8) = 150 * k + 36 := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15⟩ := closedK0.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 33 * k + 1 = 33 * k + (1 + 0) from rfl, b_res k 0 (by decide), c0, c1]
  · rw [show 33 * k + 2 = 33 * k + (1 + 1) from rfl, b_res k 1 (by decide), c2, c3]
  · rw [show 33 * k + 3 = 33 * k + (1 + 2) from rfl, b_res k 2 (by decide), c4, c5]
  · rw [show 33 * k + 4 = 33 * k + (1 + 3) from rfl, b_res k 3 (by decide), c6, c7]
  · rw [show 33 * k + 5 = 33 * k + (1 + 4) from rfl, b_res k 4 (by decide), c8, c9]
  · rw [show 33 * k + 6 = 33 * k + (1 + 5) from rfl, b_res k 5 (by decide), c10, c11]
  · rw [show 33 * k + 7 = 33 * k + (1 + 6) from rfl, b_res k 6 (by decide), c12, c13]
  · rw [show 33 * k + 8 = 33 * k + (1 + 7) from rfl, b_res k 7 (by decide), c14, c15]

theorem a_closed1 (k : ℕ) :
    a (33 * k + 9) = 150 * k + 36 ∧
    a (33 * k + 10) = 150 * k + 48 ∧
    a (33 * k + 11) = 150 * k + 48 ∧
    a (33 * k + 12) = 150 * k + 54 ∧
    a (33 * k + 13) = 150 * k + 66 ∧
    a (33 * k + 14) = 150 * k + 60 ∧
    a (33 * k + 15) = 150 * k + 66 ∧
    a (33 * k + 16) = 150 * k + 72 := by
  obtain ⟨c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31⟩ := closedK1.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 33 * k + 9 = 33 * k + (1 + 8) from rfl, b_res k 8 (by decide), c16, c17]
  · rw [show 33 * k + 10 = 33 * k + (1 + 9) from rfl, b_res k 9 (by decide), c18, c19]
  · rw [show 33 * k + 11 = 33 * k + (1 + 10) from rfl, b_res k 10 (by decide), c20, c21]
  · rw [show 33 * k + 12 = 33 * k + (1 + 11) from rfl, b_res k 11 (by decide), c22, c23]
  · rw [show 33 * k + 13 = 33 * k + (1 + 12) from rfl, b_res k 12 (by decide), c24, c25]
  · rw [show 33 * k + 14 = 33 * k + (1 + 13) from rfl, b_res k 13 (by decide), c26, c27]
  · rw [show 33 * k + 15 = 33 * k + (1 + 14) from rfl, b_res k 14 (by decide), c28, c29]
  · rw [show 33 * k + 16 = 33 * k + (1 + 15) from rfl, b_res k 15 (by decide), c30, c31]

theorem a_closed2 (k : ℕ) :
    a (33 * k + 17) = 150 * k + 78 ∧
    a (33 * k + 18) = 150 * k + 84 ∧
    a (33 * k + 19) = 150 * k + 90 ∧
    a (33 * k + 20) = 150 * k + 84 ∧
    a (33 * k + 21) = 150 * k + 96 ∧
    a (33 * k + 22) = 150 * k + 102 ∧
    a (33 * k + 23) = 150 * k + 102 ∧
    a (33 * k + 24) = 150 * k + 114 := by
  obtain ⟨c32, c33, c34, c35, c36, c37, c38, c39, c40, c41, c42, c43, c44, c45, c46, c47⟩ := closedK2.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 33 * k + 17 = 33 * k + (1 + 16) from rfl, b_res k 16 (by decide), c32, c33]
  · rw [show 33 * k + 18 = 33 * k + (1 + 17) from rfl, b_res k 17 (by decide), c34, c35]
  · rw [show 33 * k + 19 = 33 * k + (1 + 18) from rfl, b_res k 18 (by decide), c36, c37]
  · rw [show 33 * k + 20 = 33 * k + (1 + 19) from rfl, b_res k 19 (by decide), c38, c39]
  · rw [show 33 * k + 21 = 33 * k + (1 + 20) from rfl, b_res k 20 (by decide), c40, c41]
  · rw [show 33 * k + 22 = 33 * k + (1 + 21) from rfl, b_res k 21 (by decide), c42, c43]
  · rw [show 33 * k + 23 = 33 * k + (1 + 22) from rfl, b_res k 22 (by decide), c44, c45]
  · rw [show 33 * k + 24 = 33 * k + (1 + 23) from rfl, b_res k 23 (by decide), c46, c47]

theorem a_closed3 (k : ℕ) :
    a (33 * k + 25) = 150 * k + 114 ∧
    a (33 * k + 26) = 150 * k + 114 ∧
    a (33 * k + 27) = 150 * k + 120 ∧
    a (33 * k + 28) = 150 * k + 132 ∧
    a (33 * k + 29) = 150 * k + 132 ∧
    a (33 * k + 30) = 150 * k + 138 ∧
    a (33 * k + 31) = 150 * k + 138 ∧
    a (33 * k + 32) = 150 * k + 144 := by
  obtain ⟨c48, c49, c50, c51, c52, c53, c54, c55, c56, c57, c58, c59, c60, c61, c62, c63⟩ := closedK3.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 33 * k + 25 = 33 * k + (1 + 24) from rfl, b_res k 24 (by decide), c48, c49]
  · rw [show 33 * k + 26 = 33 * k + (1 + 25) from rfl, b_res k 25 (by decide), c50, c51]
  · rw [show 33 * k + 27 = 33 * k + (1 + 26) from rfl, b_res k 26 (by decide), c52, c53]
  · rw [show 33 * k + 28 = 33 * k + (1 + 27) from rfl, b_res k 27 (by decide), c54, c55]
  · rw [show 33 * k + 29 = 33 * k + (1 + 28) from rfl, b_res k 28 (by decide), c56, c57]
  · rw [show 33 * k + 30 = 33 * k + (1 + 29) from rfl, b_res k 29 (by decide), c58, c59]
  · rw [show 33 * k + 31 = 33 * k + (1 + 30) from rfl, b_res k 30 (by decide), c60, c61]
  · rw [show 33 * k + 32 = 33 * k + (1 + 31) from rfl, b_res k 31 (by decide), c62, c63]

theorem a_closed4 (k : ℕ) :
    a (33 * k + 33) = 150 * k + 150 := by
  obtain ⟨c64, c65⟩ := closedK4.down
  simp only [a_eq_b]
  rw [show 33 * k + 33 = 33 * k + (1 + 32) from rfl, b_res k 32 (by decide), c64, c65]

/-- The closed form per residue of n mod 33, for n ≥ 1. -/
theorem a_closed (k : ℕ) :
    a (33 * k + 1) = 150 * k + 6 ∧
    a (33 * k + 2) = 150 * k + 12 ∧
    a (33 * k + 3) = 150 * k + 12 ∧
    a (33 * k + 4) = 150 * k + 18 ∧
    a (33 * k + 5) = 150 * k + 18 ∧
    a (33 * k + 6) = 150 * k + 30 ∧
    a (33 * k + 7) = 150 * k + 36 ∧
    a (33 * k + 8) = 150 * k + 36 ∧
    a (33 * k + 9) = 150 * k + 36 ∧
    a (33 * k + 10) = 150 * k + 48 ∧
    a (33 * k + 11) = 150 * k + 48 ∧
    a (33 * k + 12) = 150 * k + 54 ∧
    a (33 * k + 13) = 150 * k + 66 ∧
    a (33 * k + 14) = 150 * k + 60 ∧
    a (33 * k + 15) = 150 * k + 66 ∧
    a (33 * k + 16) = 150 * k + 72 ∧
    a (33 * k + 17) = 150 * k + 78 ∧
    a (33 * k + 18) = 150 * k + 84 ∧
    a (33 * k + 19) = 150 * k + 90 ∧
    a (33 * k + 20) = 150 * k + 84 ∧
    a (33 * k + 21) = 150 * k + 96 ∧
    a (33 * k + 22) = 150 * k + 102 ∧
    a (33 * k + 23) = 150 * k + 102 ∧
    a (33 * k + 24) = 150 * k + 114 ∧
    a (33 * k + 25) = 150 * k + 114 ∧
    a (33 * k + 26) = 150 * k + 114 ∧
    a (33 * k + 27) = 150 * k + 120 ∧
    a (33 * k + 28) = 150 * k + 132 ∧
    a (33 * k + 29) = 150 * k + 132 ∧
    a (33 * k + 30) = 150 * k + 138 ∧
    a (33 * k + 31) = 150 * k + 138 ∧
    a (33 * k + 32) = 150 * k + 144 ∧
    a (33 * k + 33) = 150 * k + 150 := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7⟩ := a_closed0 k
  obtain ⟨x8, x9, x10, x11, x12, x13, x14, x15⟩ := a_closed1 k
  obtain ⟨x16, x17, x18, x19, x20, x21, x22, x23⟩ := a_closed2 k
  obtain ⟨x24, x25, x26, x27, x28, x29, x30, x31⟩ := a_closed3 k
  have x32 := a_closed4 k
  exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32⟩

def controlsK : PLift ((List.range 50).map b = [1, 6, 12, 12, 18, 18, 30, 36, 36, 36, 48, 48, 54, 66, 60, 66, 72, 78, 84, 90, 84, 96, 102, 102, 114, 114, 114, 120, 132, 132, 138, 138, 144, 150, 156, 162, 162, 168, 168, 180, 186, 186, 186, 198, 198, 204, 216, 210, 216, 222]) :=
  ⟨by decide +kernel⟩

/-- Controls: the entry's data a(0..49). -/
theorem controls : (List.range 50).map a =
    [1, 6, 12, 12, 18, 18, 30, 36, 36, 36, 48, 48, 54, 66, 60, 66, 72, 78, 84, 90, 84, 96, 102, 102, 114, 114, 114, 120, 132, 132, 138, 138, 144, 150, 156, 162, 162, 168, 168, 180, 186, 186, 186, 198, 198, 204, 216, 210, 216, 222] := by
  rw [show a = b from funext a_eq_b]
  exact controlsK.down

/-! The steps satisfy the recurrence, on one period of the residues (negative terms moved across). -/

def drec_baseK : PLift (∀ t : ℕ, t < 33 → dv (t + 14) + dv (t + 0) = dv (t + 11) + dv (t + 3)) :=
  ⟨by decide +kernel⟩

theorem drec_base : ∀ t : ℕ, t < 33 → dv (t + 14) + dv (t + 0) = dv (t + 11) + dv (t + 3) := drec_baseK.down

theorem drec (t : ℕ) : (dv (t + 14) : ℤ) = (dv (t + 11) : ℤ) + (dv (t + 3) : ℤ) - (dv (t + 0) : ℤ) := by
  have e : ∀ o : ℕ, dv (t + o) = dv (t % 33 + o) := fun o => by
    rw [dv, dv, Nat.mod_add_mod]
  rw [e 0, e 3, e 11, e 14]
  have h := congrArg (Nat.cast : ℕ → ℤ) (drec_base (t % 33) (Nat.mod_lt _ (by norm_num)))
  push_cast at h
  linarith

/-! The recurrence on its first 33 terms, by the kernel (negative terms moved across). -/

def recur_baseK : PLift (∀ q : ℕ, q < 33 → b (q + 15) + b (q + 1) = b (q + 12) + b (q + 4)) :=
  ⟨by decide +kernel⟩

theorem recur_base : ∀ q : ℕ, q < 33 → b (q + 15) + b (q + 1) = b (q + 12) + b (q + 4) := recur_baseK.down

theorem b_recur (q : ℕ) : (b (q + 15) : ℤ) = b (q + 12) + b (q + 4) - b (q + 1) := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rcases (show q < 33 ∨ 33 ≤ q by omega) with hq | hq
    · have h := congrArg (Nat.cast : ℕ → ℤ) (recur_base q hq)
      push_cast at h
      linarith
    · obtain ⟨v, rfl⟩ : ∃ v, q = v + 33 := ⟨q - 33, by omega⟩
      have h0 : (b (v + 15) : ℤ) = b (v + 12) + b (v + 4) - b (v + 1) := ih (v + 0) (by omega)
      have hd := drec v
      have s1 : (b (v + 34) : ℤ) = b (v + 1) + dv (v + 0) := by
        have h := b_step (v + 1) (le_trans (by decide : 1 ≤ 1) (Nat.le_add_left _ v))
        rw [show v + 1 + 33 = v + 34 from Nat.add_assoc _ _ _,
          show v + 1 - 1 = v + 0 from Nat.add_sub_assoc (by decide : 1 ≤ 1) v] at h
        exact_mod_cast h
      have s4 : (b (v + 37) : ℤ) = b (v + 4) + dv (v + 3) := by
        have h := b_step (v + 4) (le_trans (by decide : 1 ≤ 4) (Nat.le_add_left _ v))
        rw [show v + 4 + 33 = v + 37 from Nat.add_assoc _ _ _,
          show v + 4 - 1 = v + 3 from Nat.add_sub_assoc (by decide : 1 ≤ 4) v] at h
        exact_mod_cast h
      have s12 : (b (v + 45) : ℤ) = b (v + 12) + dv (v + 11) := by
        have h := b_step (v + 12) (le_trans (by decide : 1 ≤ 12) (Nat.le_add_left _ v))
        rw [show v + 12 + 33 = v + 45 from Nat.add_assoc _ _ _,
          show v + 12 - 1 = v + 11 from Nat.add_sub_assoc (by decide : 1 ≤ 12) v] at h
        exact_mod_cast h
      have s15 : (b (v + 48) : ℤ) = b (v + 15) + dv (v + 14) := by
        have h := b_step (v + 15) (le_trans (by decide : 1 ≤ 15) (Nat.le_add_left _ v))
        rw [show v + 15 + 33 = v + 48 from Nat.add_assoc _ _ _,
          show v + 15 - 1 = v + 14 from Nat.add_sub_assoc (by decide : 1 ≤ 15) v] at h
        exact_mod_cast h
      show (b (v + 48) : ℤ) = b (v + 45) + b (v + 37) - b (v + 34)
      linear_combination s15 - (1) * s12 - (1) * s4 - (-1) * s1 + h0 + hd

/-- The recurrence. -/
theorem recur : ∀ n : ℕ, 14 < n → (a n : ℤ) = a (n - 3) + a (n - 11) - a (n - 14) := by
  intro n hn
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 15 := ⟨n - 15, by omega⟩
  rw [show q + 15 - 3 = q + 12 from Nat.add_sub_assoc (by decide : 3 ≤ 15) q, show q + 15 - 11 = q + 4 from Nat.add_sub_assoc (by decide : 11 ≤ 15) q, show q + 15 - 14 = q + 1 from Nat.add_sub_assoc (by decide : 14 ≤ 15) q]
  simp only [a_eq_b]
  exact b_recur q

/-- b (n - k) for k ≤ n, and [n = j]: the shapes of the coefficients of the g.f. -/
def bk (n k : ℕ) : ℕ := cond (Nat.ble k n) (b (Nat.sub n k)) 0

def ind (n j : ℕ) : ℕ := cond (Nat.beq n j) 1 0

theorem cast_bk (n k : ℕ) : ((bk n k : ℕ) : ℚ) = if k ≤ n then ((b (n - k) : ℕ) : ℚ) else 0 := by
  rw [bk]
  by_cases h : k ≤ n
  · rw [if_pos h, Nat.ble_eq_true_of_le h]
    rfl
  · rw [if_neg h]
    cases hb : Nat.ble k n
    · simp
    · exact absurd (Nat.le_of_ble_eq_true hb) h

theorem cast_ind (n j : ℕ) : ((ind n j : ℕ) : ℚ) = if n = j then 1 else 0 := by
  rw [ind]
  by_cases h : n = j
  · subst h
    rw [Nat.beq_refl, if_pos rfl]
    simp
  · rw [if_neg h, beq_ff _ _ h]
    simp

/-- The coefficients of A * DEN and NUM agree below 15, in natural numbers (negative terms moved
across). -/
def gfL (n : ℕ) : ℕ := Nat.add (b n) (bk n 14)

def gfR (n : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (bk n 3) (bk n 11)) (ind n 0)) (Nat.mul 6 (ind n 1))) (Nat.mul 12 (ind n 2))) (Nat.mul 11 (ind n 3))) (Nat.mul 12 (ind n 4))) (Nat.mul 6 (ind n 5))) (Nat.mul 18 (ind n 6))) (Nat.mul 18 (ind n 7))) (Nat.mul 18 (ind n 8))) (Nat.mul 6 (ind n 9))) (Nat.mul 12 (ind n 10))) (Nat.mul 11 (ind n 11))) (Nat.mul 12 (ind n 12))) (Nat.mul 6 (ind n 13))) (ind n 14)

def gfK : PLift ((allR 15 fun n => Nat.beq (gfL n) (gfR n)) = true) :=
  ⟨by decide +kernel⟩

/-- The coefficient identity of the g.f. below 15, from the kernel check. -/
theorem gf_low (n : ℕ) (hn : n < 15) :
    1 * (b (n) : ℚ) - 1 * (if 3 ≤ n then (b (n - 3) : ℚ) else 0) - 1 * (if 11 ≤ n then (b (n - 11) : ℚ) else 0) + 1 * (if 14 ≤ n then (b (n - 14) : ℚ) else 0) =
      (if n = 0 then (1 : ℚ) else 0) * 1 + (if n = 1 then (1 : ℚ) else 0) * 6 + (if n = 2 then (1 : ℚ) else 0) * 12 + (if n = 3 then (1 : ℚ) else 0) * 11 + (if n = 4 then (1 : ℚ) else 0) * 12 + (if n = 5 then (1 : ℚ) else 0) * 6 + (if n = 6 then (1 : ℚ) else 0) * 18 + (if n = 7 then (1 : ℚ) else 0) * 18 + (if n = 8 then (1 : ℚ) else 0) * 18 + (if n = 9 then (1 : ℚ) else 0) * 6 + (if n = 10 then (1 : ℚ) else 0) * 12 + (if n = 11 then (1 : ℚ) else 0) * 11 + (if n = 12 then (1 : ℚ) else 0) * 12 + (if n = 13 then (1 : ℚ) else 0) * 6 + (if n = 14 then (1 : ℚ) else 0) * 1 := by
  have h := (allR_iff _ _).1 gfK.down n hn
  rw [Nat.beq_eq] at h
  have hq := congrArg (Nat.cast : ℕ → ℚ) h
  simp only [gfL, gfR, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    Nat.cast_zero, cast_bk, cast_ind] at hq
  linarith

/-- The coefficient identity of the g.f. from 15 on, from the recurrence. -/
theorem gf_high (q : ℕ) :
    1 * (b (q + 15) : ℚ) - 1 * (if 3 ≤ q + 15 then (b (q + 15 - 3) : ℚ) else 0) - 1 * (if 11 ≤ q + 15 then (b (q + 15 - 11) : ℚ) else 0) + 1 * (if 14 ≤ q + 15 then (b (q + 15 - 14) : ℚ) else 0) =
      (if q + 15 = 0 then (1 : ℚ) else 0) * 1 + (if q + 15 = 1 then (1 : ℚ) else 0) * 6 + (if q + 15 = 2 then (1 : ℚ) else 0) * 12 + (if q + 15 = 3 then (1 : ℚ) else 0) * 11 + (if q + 15 = 4 then (1 : ℚ) else 0) * 12 + (if q + 15 = 5 then (1 : ℚ) else 0) * 6 + (if q + 15 = 6 then (1 : ℚ) else 0) * 18 + (if q + 15 = 7 then (1 : ℚ) else 0) * 18 + (if q + 15 = 8 then (1 : ℚ) else 0) * 18 + (if q + 15 = 9 then (1 : ℚ) else 0) * 6 + (if q + 15 = 10 then (1 : ℚ) else 0) * 12 + (if q + 15 = 11 then (1 : ℚ) else 0) * 11 + (if q + 15 = 12 then (1 : ℚ) else 0) * 12 + (if q + 15 = 13 then (1 : ℚ) else 0) * 6 + (if q + 15 = 14 then (1 : ℚ) else 0) * 1 := by
  have h : (b (q + 15) : ℤ) = b (q + 12) + b (q + 4) - b (q + 1) := b_recur (q + 0)
  have hq := congrArg (fun z : ℤ => (z : ℚ)) h
  push_cast at hq
  simp only [show q + 15 - 3 = q + 12 from Nat.add_sub_assoc (by decide : 3 ≤ 15) q, show q + 15 - 11 = q + 4 from Nat.add_sub_assoc (by decide : 11 ≤ 15) q, show q + 15 - 14 = q + 1 from Nat.add_sub_assoc (by decide : 14 ≤ 15) q, show 3 ≤ q + 15 from le_trans (by decide : 3 ≤ 15) (Nat.le_add_left 15 q), show 11 ≤ q + 15 from le_trans (by decide : 11 ≤ 15) (Nat.le_add_left 15 q), show 14 ≤ q + 15 from le_trans (by decide : 14 ≤ 15) (Nat.le_add_left 15 q), show ¬ q + 15 = 0 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 15) (Nat.le_add_left 15 q)), show ¬ q + 15 = 1 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 1 < 15) (Nat.le_add_left 15 q)), show ¬ q + 15 = 2 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 2 < 15) (Nat.le_add_left 15 q)), show ¬ q + 15 = 3 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 3 < 15) (Nat.le_add_left 15 q)), show ¬ q + 15 = 4 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 4 < 15) (Nat.le_add_left 15 q)), show ¬ q + 15 = 5 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 5 < 15) (Nat.le_add_left 15 q)), show ¬ q + 15 = 6 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 6 < 15) (Nat.le_add_left 15 q)), show ¬ q + 15 = 7 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 7 < 15) (Nat.le_add_left 15 q)), show ¬ q + 15 = 8 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 8 < 15) (Nat.le_add_left 15 q)), show ¬ q + 15 = 9 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 9 < 15) (Nat.le_add_left 15 q)), show ¬ q + 15 = 10 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 10 < 15) (Nat.le_add_left 15 q)), show ¬ q + 15 = 11 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 11 < 15) (Nat.le_add_left 15 q)), show ¬ q + 15 = 12 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 12 < 15) (Nat.le_add_left 15 q)), show ¬ q + 15 = 13 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 13 < 15) (Nat.le_add_left 15 q)), show ¬ q + 15 = 14 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 14 < 15) (Nat.le_add_left 15 q)), if_true, if_false]
  linear_combination (1) * hq

open PowerSeries in
/-- The denominator times A, as a sum of monomials. -/
theorem gf_den (A : ℚ⟦X⟧) : A * (X ^ 14 - X ^ 11 - X ^ 3 + 1) = C 1 * A - C 1 * (A * X ^ 3) - C 1 * (A * X ^ 11) + C 1 * (A * X ^ 14) := by
  simp only [map_one]
  ring

open PowerSeries in
/-- The numerator as a sum of monomials. -/
theorem gf_num : (X ^ 14 + 6 * X ^ 13 + 12 * X ^ 12 + 11 * X ^ 11 + 12 * X ^ 10 + 6 * X ^ 9 + 18 * X ^ 8 + 18 * X ^ 7 + 18 * X ^ 6 + 6 * X ^ 5 + 12 * X ^ 4 + 11 * X ^ 3 + 12 * X ^ 2 + 6 * X + 1 : ℚ⟦X⟧) = X ^ 0 * C 1 + X ^ 1 * C 6 + X ^ 2 * C 12 + X ^ 3 * C 11 + X ^ 4 * C 12 + X ^ 5 * C 6 + X ^ 6 * C 18 + X ^ 7 * C 18 + X ^ 8 * C 18 + X ^ 9 * C 6 + X ^ 10 * C 12 + X ^ 11 * C 11 + X ^ 12 * C 12 + X ^ 13 * C 6 + X ^ 14 * C 1 := by
  simp only [map_ofNat, map_one]
  ring

open PowerSeries in
/-- The generating function. -/
theorem gf : PowerSeries.mk (fun n => (a n : ℚ)) * (X ^ 14 - X ^ 11 - X ^ 3 + 1) =
      X ^ 14 + 6 * X ^ 13 + 12 * X ^ 12 + 11 * X ^ 11 + 12 * X ^ 10 + 6 * X ^ 9 + 18 * X ^ 8 + 18 * X ^ 7 + 18 * X ^ 6 + 6 * X ^ 5 + 12 * X ^ 4 + 11 * X ^ 3 + 12 * X ^ 2 + 6 * X + 1 := by
  set A : ℚ⟦X⟧ := PowerSeries.mk (fun n => (a n : ℚ)) with hA
  rw [gf_den A, gf_num]
  ext n
  have hc : ∀ k, coeff k A = (b k : ℚ) := fun k => by rw [hA, coeff_mk, a_eq_b]
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_C, coeff_X_pow, coeff_mul_X_pow', hc]
  rcases Nat.lt_or_ge n 15 with hn | hn
  · linarith [gf_low n hn]
  · obtain ⟨q, rfl⟩ : ∃ q, n = q + 15 := ⟨n - 15, by omega⟩
    linarith [gf_high q]

end Count

open PowerSeries in
/-- The generating function. -/
theorem gf : PowerSeries.mk (fun n => (a n : ℚ)) * (X ^ 14 - X ^ 11 - X ^ 3 + 1) =
      X ^ 14 + 6 * X ^ 13 + 12 * X ^ 12 + 11 * X ^ 11 + 12 * X ^ 10 + 6 * X ^ 9 + 18 * X ^ 8 + 18 * X ^ 7 + 18 * X ^ 6 + 6 * X ^ 5 + 12 * X ^ 4 + 11 * X ^ 3 + 12 * X ^ 2 + 6 * X + 1 := Count.gf

/-- The recurrence. -/
theorem recur : ∀ n : ℕ, 14 < n → (a n : ℤ) = a (n - 3) + a (n - 11) - a (n - 14) := Count.recur

/-- Controls: the entry's data a(0..49). -/
theorem controls : (List.range 50).map a =
    [1, 6, 12, 12, 18, 18, 30, 36, 36, 36, 48, 48, 54, 66, 60, 66, 72, 78, 84, 90, 84, 96, 102, 102, 114, 114, 114, 120, 132, 132, 138, 138, 144, 150, 156, 162, 162, 168, 168, 180, 186, 186, 186, 198, 198, 204, 216, 210, 216, 222] := Count.controls

/-- The step a(n + 33) = a(n) + 150 for n ≥ 1. -/
theorem a_step (n : ℕ) (hn : 1 ≤ n) : a (n + 33) = a n + 150 := Count.a_step n hn

/-- The closed form per residue of n mod 33, for n ≥ 1. -/
theorem a_closed (k : ℕ) :
    a (33 * k + 1) = 150 * k + 6 ∧
    a (33 * k + 2) = 150 * k + 12 ∧
    a (33 * k + 3) = 150 * k + 12 ∧
    a (33 * k + 4) = 150 * k + 18 ∧
    a (33 * k + 5) = 150 * k + 18 ∧
    a (33 * k + 6) = 150 * k + 30 ∧
    a (33 * k + 7) = 150 * k + 36 ∧
    a (33 * k + 8) = 150 * k + 36 ∧
    a (33 * k + 9) = 150 * k + 36 ∧
    a (33 * k + 10) = 150 * k + 48 ∧
    a (33 * k + 11) = 150 * k + 48 ∧
    a (33 * k + 12) = 150 * k + 54 ∧
    a (33 * k + 13) = 150 * k + 66 ∧
    a (33 * k + 14) = 150 * k + 60 ∧
    a (33 * k + 15) = 150 * k + 66 ∧
    a (33 * k + 16) = 150 * k + 72 ∧
    a (33 * k + 17) = 150 * k + 78 ∧
    a (33 * k + 18) = 150 * k + 84 ∧
    a (33 * k + 19) = 150 * k + 90 ∧
    a (33 * k + 20) = 150 * k + 84 ∧
    a (33 * k + 21) = 150 * k + 96 ∧
    a (33 * k + 22) = 150 * k + 102 ∧
    a (33 * k + 23) = 150 * k + 102 ∧
    a (33 * k + 24) = 150 * k + 114 ∧
    a (33 * k + 25) = 150 * k + 114 ∧
    a (33 * k + 26) = 150 * k + 114 ∧
    a (33 * k + 27) = 150 * k + 120 ∧
    a (33 * k + 28) = 150 * k + 132 ∧
    a (33 * k + 29) = 150 * k + 132 ∧
    a (33 * k + 30) = 150 * k + 138 ∧
    a (33 * k + 31) = 150 * k + 138 ∧
    a (33 * k + 32) = 150 * k + 144 ∧
    a (33 * k + 33) = 150 * k + 150 := Count.a_closed k

open PowerSeries in
/-- main of the statement, word for word. -/
theorem conjecture :
    PowerSeries.mk (fun n => (a n : ℚ)) * (X ^ 14 - X ^ 11 - X ^ 3 + 1) =
      X ^ 14 + 6 * X ^ 13 + 12 * X ^ 12 + 11 * X ^ 11 + 12 * X ^ 10 + 6 * X ^ 9 + 18 * X ^ 8 + 18 * X ^ 7 + 18 * X ^ 6 + 6 * X ^ 5 + 12 * X ^ 4 + 11 * X ^ 3 + 12 * X ^ 2 + 6 * X + 1 ∧
    ∀ n : ℕ, 14 < n → (a n : ℤ) = a (n - 3) + a (n - 11) - a (n - 14) :=
  ⟨gf, recur⟩

end OMA.S_oeis_a315575

theorem OMA.solution : type_of% @OMA.S_oeis_a315575.main :=
  OMA.S_oeis_a315575.conjecture
