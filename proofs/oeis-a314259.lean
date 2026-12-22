import OMAStatements.S_oeis_a314259

namespace OMA.P_oeis_a314259

/-- The vertex of class s in the cell (x, y) of the translation lattice is (x, y, s). -/
abbrev V := ℤ × ℤ × Fin 18

/-- Field k of the B-bit fields packed in the natural number T. -/
def tgetN (T B k : ℕ) : ℕ := T >>> (B * k) % 2 ^ B

/-- Field k of the B-bit fields packed in the natural number T, each stored as value + off. -/
def tget (T B off k : ℕ) : ℤ := (tgetN T B k : ℤ) - (off : ℤ)

def CcT (s : ℕ) : ℕ :=
  match s with
  | 0 => 150119987579016
  | 1 => 111271188618681
  | 2 => 110098377404106
  | 3 => 148869598522281
  | 4 => 130182482143896
  | 5 => 166314915778011
  | 6 => 111344488271016
  | 7 => 128863088401866
  | 8 => 167561009867706
  | 9 => 130109182491561
  | 10 => 147550204780251
  | 11 => 166388198653131
  | 12 => 127616994312171
  | 13 => 130035899616441
  | 14 => 128789788749531
  | 15 => 148796298869946
  | 16 => 146377393565676
  | 17 => 147623504432586
  | _ => 0

/-- The potential of facet i is Ac i * x + Bc i * y + Cc s i at (x, y, s). -/
def Ac (i : Fin 12) : ℤ := tget 185079609998556 4 8 i.val

def Bc (i : Fin 12) : ℤ := tget 92584072240296 4 8 i.val

def Cc (s : Fin 18) (i : Fin 12) : ℤ := tget (CcT s.val) 4 8 i.val

def AcN (i : ℕ) : ℕ := tgetN 185079609998556 4 i

def BcN (i : ℕ) : ℕ := tgetN 92584072240296 4 i

def CcN (s i : ℕ) : ℕ := tgetN (CcT s) 4 i

theorem Ac_eq (i : Fin 12) : Ac i = (AcN i.val : ℤ) - 8 := rfl

theorem Bc_eq (i : Fin 12) : Bc i = (BcN i.val : ℤ) - 8 := rfl

theorem Cc_eq (s : Fin 18) (i : Fin 12) : Cc s i = (CcN s.val i.val : ℤ) - 8 := rfl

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
  max_le (max_le (max_le (max_le (max_le (max_le (max_le (max_le (max_le (max_le (max_le ((h0)) h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11

theorem F_le_all (v : V) (t : ℤ) (h : ∀ i, pot v i ≤ t) : F v ≤ t :=
  F_le v t (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7) (h 8) (h 9) (h 10) (h 11)

theorem max_ex {v : V} {a b : ℤ} (ha : ∃ i, a = pot v i) (hb : ∃ i, b = pot v i) :
    ∃ i, max a b = pot v i := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem exists_F (v : V) : ∃ i, F v = pot v i :=
  max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (max_ex ((⟨0, rfl⟩)) ⟨1, rfl⟩) ⟨2, rfl⟩) ⟨3, rfl⟩) ⟨4, rfl⟩) ⟨5, rfl⟩) ⟨6, rfl⟩) ⟨7, rfl⟩) ⟨8, rfl⟩) ⟨9, rfl⟩) ⟨10, rfl⟩) ⟨11, rfl⟩

/-- The change of the potential of facet j along the edge e. -/
def dl (e : Fin 18 × Fin 18 × ℤ × ℤ) (j : Fin 12) : ℤ := Ac j * e.2.2.1 + Bc j * e.2.2.2 + Cc e.2.1 j - Cc e.1 j

theorem E_step : ∀ e ∈ OMA.S_oeis_a314259.E, ∀ j : Fin 12, dl e j ≤ 1 ∧ -dl e j ≤ 1 := by
  decide +kernel

theorem E_move : ∀ e ∈ OMA.S_oeis_a314259.E, e.2.2.1 ≠ 0 ∨ e.2.2.2 ≠ 0 ∨ e.1 ≠ e.2.1 := by
  decide +kernel

theorem adj_of_mem (e : Fin 18 × Fin 18 × ℤ × ℤ) (he : e ∈ OMA.S_oeis_a314259.E) (x y : ℤ) :
    OMA.S_oeis_a314259.G.Adj (x, y, e.1) (x + e.2.2.1, y + e.2.2.2, e.2.1) := by
  rw [OMA.S_oeis_a314259.G, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl ⟨e, he, rfl, rfl, rfl, rfl⟩⟩
  intro h
  simp only [Prod.mk.injEq] at h
  rcases E_move e he with h' | h' | h' <;> omega

/-- Along an edge e the potential of facet j changes by dl e j. -/
theorem shift (x y : ℤ) (e : Fin 18 × Fin 18 × ℤ × ℤ) (j : Fin 12) :
    pot (x + e.2.2.1, y + e.2.2.2, e.2.1) j = pot (x, y, e.1) j + dl e j := by
  simp only [pot, dl]
  ring

theorem lip (u w : V) (h : OMA.S_oeis_a314259.G.Adj u w) : F w ≤ F u + 1 := by
  rw [OMA.S_oeis_a314259.G, SimpleGraph.fromRel_adj] at h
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

theorem step_down (v w : V) (hadj : OMA.S_oeis_a314259.G.Adj v w) (h : ∀ j, pot w j ≤ F v - 1) : F w + 1 = F v := by
  have hw := F_le_all w (F v - 1) h
  have hl := lip w v hadj.symm
  omega

theorem pair_of {a f b : ℤ} (hl : a ≤ f) (hf : f = b) : a ≤ b + 0 := by omega

theorem bound_of {r f b : ℤ} (hr : r < f) (hf : f = b) : r + 1 ≤ b := by omega

theorem not_pair2 {a b : ℤ} (h : ¬ a ≤ b + (-2)) : b ≤ a + 1 := by omega

theorem farkas (x y : ℤ) (s : Fin 18) (a1 b1 a2 b2 a3 b3 i0 : Fin 12) (t1 t2 t3 r l1 l2 l3 l0 : ℤ)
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
adjacent to i, the fields k1, k2, m1, m2, m0, mj of entry i * 12 + j. -/
def fdN (i j f : ℕ) : ℕ := tgetN 6129796617970550136900921008599611773594957724731155092082428140584067362404105006075683523821905598615494755473573561578443640381250847078929411071377157658215338594900706861884307488098762357973127600219406637799646445741302838280692414888366447295758855166677105454056427188250244344393578137266005307726621462495351661508315931467278688283120866798296174067463882591898961845577297807379941828828160078267600017234853950738512876124713159152773327581300350836766939469672164900368298411591524364822421492191212413596858603528899664860173398599439979866794420691735588856444191115165879578388641881648397505502948134919848932383909718944006780214668999817481948155075029468120185468969448934294165431041227224998808497125142020114916511574970294501981749723031655674451488512340606045449032854280551984792331802928672132899411408126461736076556149044608901699305789856375559086314327806933142553923446867846789331008083133745525259082254744804238280056832304629948902940462571417316666759876683072448413352319663559648617607490560578441744045890762729367960249204948077823469112009361988818771899991602583298213587705744958628905706378649214181054615463751758213537605942626352902008054355746399941420728895434734718569378796891888481375366569138218940763575599816290502325567488 5 ((i * 12 + j) * 6 + f)

def fd (i j : Fin 12) (f : ℕ) : ℤ := (fdN i.val j.val f : ℤ)

def fk1 (i j : Fin 12) : Fin 12 := ⟨fdN i.val j.val 0 % 12, Nat.mod_lt _ (by norm_num)⟩

def fk2 (i j : Fin 12) : Fin 12 := ⟨fdN i.val j.val 1 % 12, Nat.mod_lt _ (by norm_num)⟩

def fm1 (i j : Fin 12) : ℤ := fd i j 2

def fm2 (i j : Fin 12) : ℤ := fd i j 3

def fm0 (i j : Fin 12) : ℤ := fd i j 4

def fmj (i j : Fin 12) : ℤ := fd i j 5

/-- The edges of E by position p, in natural numbers. -/
def srcv (p : ℕ) : ℕ := tgetN 1838167216101106100644072874551714064487427630322329716741820220708167824603902580508811217017040048486045425429644272089206939016356994668641694878007296 5 p

def dstv (p : ℕ) : ℕ := tgetN 1614939480703163528053696747031216343647704255987684453934693251298125774722244679606957838957891570871492000471878371542549444465830434036094887396743329 5 p

def dxv (p : ℕ) : ℕ := tgetN 8570368418454306319917047269932163813846780504528341913916433 2 p

def dyv (p : ℕ) : ℕ := tgetN 8570336236049409638302049605675537369940791509626993694300228 2 p

def dlvN (p j : ℕ) : ℕ := tgetN 3743149627967446443910030472114885289259081745496294295266809128349951324787904660206824674436691351427345283365298205303039686558089157801491704592838457250771450969951801512379947081002082868148030227605205015405180176354812127325143137825059573797248870142673950052122707301473109343056512959175068331985009031298260097737950791936936278810804279737229332520616896570539942799654102515240596004078578346784191421665571127465411885604355259115337889172533727245131188189709323564273852704231510098067887168932365091914177650114537450280114032345325812791723136747478147206616371605831104351165519520097559093916639450407992582510126421922041668839428548010965026381838136013858551107171275316604081377414219057291470442386628241943922991977254101561538294308570561534075127692884252033971516473338430851270803897327076911199939769577521183449317282894865290163051124026898420695778382674095800821238002352239373045124500871131742722767246854755491070866478474910210696457770454178602153539889748656979366029449771887273028581708538084623416279650929561840787327318426681644020717618350026730942143436395235478689613738752170672954043438691334041674093088999607469322266123170793336527823947958607458478932611796367019851880153240176242482413909452000911806110580665143728686395025774849299247492039682699250563973177060067342607586304542272386506775885439022151736359985380419166211959600152288077416891520622930346559373322385467011633623780528199476073966748807657392537 4 (p * 12 + j)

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

def farXYN (i j : ℕ) : Bool :=
  (fdN i j 2 * AcN (fdN i j 0 % 12) + fdN i j 3 * AcN (fdN i j 1 % 12) + fdN i j 5 * AcN i + fdN i j 4 * 8 ==
      (fdN i j 2 + fdN i j 3 + fdN i j 4) * AcN i + fdN i j 5 * AcN j) &&
    (fdN i j 2 * BcN (fdN i j 0 % 12) + fdN i j 3 * BcN (fdN i j 1 % 12) + fdN i j 5 * BcN i + fdN i j 4 * 8 ==
      (fdN i j 2 + fdN i j 3 + fdN i j 4) * BcN i + fdN i j 5 * BcN j)

def farCN (s i j : ℕ) : Bool :=
  Nat.blt ((fdN i j 2 + fdN i j 3 + fdN i j 4) * CcN s i + fdN i j 5 * (CcN s j + 1))
    (fdN i j 2 * CcN s (fdN i j 0 % 12) + fdN i j 3 * CcN s (fdN i j 1 % 12) + fdN i j 5 * CcN s i +
      fdN i j 4 * 38)

def nearB (i j : ℕ) : Bool := j == i || j == (i + 1) % 12 || j == (i + 11) % 12

def farOK : Bool := (List.range 12).all fun i => (List.range 12).all fun j => nearB i j || farXYN i j

def farCOK : Bool :=
  (List.range 18).all fun s => (List.range 12).all fun i => (List.range 12).all fun j => nearB i j || farCN s i j

def dlOK : Bool :=
  (List.range 102).all fun p =>
    decide ((OMA.S_oeis_a314259.E.getD p (0, 0, 0, 0)).1.val = srcv p ∧ (OMA.S_oeis_a314259.E.getD p (0, 0, 0, 0)).2.1.val = dstv p ∧
      (OMA.S_oeis_a314259.E.getD p (0, 0, 0, 0)).2.2.1 + 1 = (dxv p : ℤ) ∧ (OMA.S_oeis_a314259.E.getD p (0, 0, 0, 0)).2.2.2 + 1 = (dyv p : ℤ)) &&
    (List.range 12).all fun j =>
      dlvN p j + 1 * AcN j + 8 * dxv p + 1 * BcN j + 8 * dyv p + CcN (srcv p) j ==
        AcN j * dxv p + BcN j * dyv p + 16 + CcN (dstv p) j + 8

def farCert (s : Fin 18) (i j : Fin 12) : Prop :=
  0 ≤ fm1 i j ∧ 0 ≤ fm2 i j ∧ 0 ≤ fmj i j ∧ 0 ≤ fm0 i j ∧
    fm1 i j * (Ac (fk1 i j) - Ac i) + fm2 i j * (Ac (fk2 i j) - Ac i) + fmj i j * (Ac i - Ac j) - fm0 i j * Ac i = 0 ∧
    fm1 i j * (Bc (fk1 i j) - Bc i) + fm2 i j * (Bc (fk2 i j) - Bc i) + fmj i j * (Bc i - Bc j) - fm0 i j * Bc i = 0 ∧
    0 < fm1 i j * (Cc s (fk1 i j) - Cc s i - 0) + fm2 i j * (Cc s (fk2 i j) - Cc s i - 0) +
      fmj i j * (Cc s i - Cc s j - 1) + fm0 i j * (30 - Cc s i)

theorem far (s : Fin 18) (i j : Fin 12) (hc : farCert s i j) (x y : ℤ)
    (h : F (x, y, s) = pot (x, y, s) i) (hF : 29 < F (x, y, s)) :
    pot (x, y, s) j ≤ pot (x, y, s) i + (-2) := by
  by_contra hc'
  exact farkas x y s (fk1 i j) i (fk2 i j) i i j i 0 0 1 30 (fm1 i j) (fm2 i j) (fmj i j) (fm0 i j) hc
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

def ruleT : ℕ := 20118859149860402447329176017630153687788186717114715535084110425167545671512510346641531527904514632805224267915492172988429336467493387152143551285501413113994063678710144450443138655069386900319507232167130395850535533206754833382208578871269457387676219684395288082540630783467533864244127940965656343066350360602168062478683364818059044582693255353778949909791201769044680656530159404706110274889842277711359504809116711337630152856156709331308689168515298204588532572419858194389979278283309851730718039066544292019553880723385061836070932669805999326490106525190756587060106569253587080255978874253156983241332027830946455974768322099054548792920661499725092446579725394624773966206148393192122731239762860508084471345809513489535557120773848876445507502483560867480485620865140869693336555075636963924627638027007656052781718512759740791408732081179382416050265367761344520610694142043358876278447545793635810568183568563789851644880577202223626579899211235681061639745165336078211555353750719329667284405943567295299834078125626494974926754503764774949072443403686032134478217780744146972999844374851603660504636635846301699008556499810200599783652667109023405402420824964482974964385859945620118497092335257106123650412574878083338159237048497506625314034647735805300543516060943882706410052699370613308973007825765291031529963274636915728133061196315472763508655281151902388186731543817204626853095442291729393124613290777704158051185140302058155231091020306996798507286504248753419971304771936629046213629459578375941662262603882772396304935282096694696134414466285768965588860665896205890399249394310830725657881105415882189879711641878855498261802223288501971478029784107091538714298295754659501431006971246263592223838206143915783748819404641667275835212297893487508183503291779877196402940070850538176116743462634507698773344437365598135369546234183571247199049845310672942840639405074190628547998646658922523893882754734605377402569879776367761201118319894279395531942956760147458769563281963808605063917878372742662485108123638472583061879546108903326088079029823369828278853675863934587081806524388651340359596873105871940537212907926916170686470379324138531726597001928687037071955450605597569996641279802886060518629830438255648607914860908063460866600427333765864232186066811158872221283787169016209970730001138588577109300575733180155488200190466778370132751673330778206262315845342168085120009775233569577866296842655641591140572795185470887256654402573264494702970933315860075149920312473143487445169659748777157482358996499046883623856333294441356613687848130571709393546384676411204485371070165874599889523845154777624034910799998421955330033257116570807916707601786142045325783006510962591344106925203907655531883429149002386813484509971666176093574399587623063231955288282787648179451867621032188867007042884964826933036626826894830160672745318150644171205736983547933060071700481307900392374725295903076443006032299407867792032674790837389052504534178972802650820103815908454969894505451941708795044421832553677362517366854428021065384833656013919949886508882402138821878143785525317928768445484026553737215699393495947550192017859092317010417584739607463295652701635449953296885222032349895047647231846158430910707889504984418973549700288933400183986440199677187969841444003914574466121935627534983529829657888058342664793601072101995092676109282371188143279560261676500029905815305057195874306246291745752346805256980367004294555653735985093610917782384384054223999604706178415275857653634821080828080873042210881125102749399876529884928358735090258169937255986737169801401244161602697965902304892777583866509969409759002447878751968322559596892594654171201005856410210323476355268214793251431836429219478740850780633100709415598435041049696748228079768256442453490319604835758381874975465479469038693724670984135163808596925411464793494894678543050505521218342459221731588692898371655831274721777485675262905634917757862489074732379647166198664488341541188084005023415409592122942197524098554370706063676332344127948732806352164708049426290076951029468726286156292
def ruleV : ℕ := 77958154993921722468289876505711228168491234977047969409558028202256639184254171013522827094809808505598242404974483827883010827691134566557750126644568033480582253067013720264846981131002353437836885763131959548823102206636023998908498956847686851336286286705777676398256021902528662493228042101544300944675686577441390353208955362830103347279570610046779289231790599341539010622620701725605752268392762034427343574452841891692852742404780967140469765737028173151392144119663048897748953204263325131389001888826043293647908465930286932092334178045221677163906743416719276471253985961078081467806060644373952166279205694333486582030049947017122962318482977195705035965814193866341789123522964310344893818185732614531566279873395820168139008460030625122158316710412001018907004934722992225298693206920569767684233460572931169551686068678174219586183091423049176204238350122516573895008454213406207830387044668188102526174288298471202322375369454661801592042828214868675486764995896514535900049358634310051047862282139704869700830634262313378938296241804683566310290811952929657376236754161725052867489361125794508582695543564993358387912087199355922924941529095223067557306226812018246613265715873547595376548114117130866750252139551199761681830898457895748982251840213458344239240248916496150355773690980573236974172802690556813508845318811279350301847835598311776839063654539067271168782323643478097469908399807510965697187287441688927556360096731745508532537419941558898804919198882534515432970336333879877809733632
def ruleW (s k : ℕ) : ℕ := ruleV >>> (48 * (ruleT >>> (7 * (s * 108 + k)) % 2 ^ 7)) % 2 ^ 48

def rd (s : Fin 18) (i : Fin 12) (c1 c2 : Fin 3) (f : ℕ) : ℤ :=
  tget (ruleW s.val (((i.val * 3 + c1.val) * 3 + c2.val))) 8 128 f

def rk (s : Fin 18) (i : Fin 12) (c1 c2 : Fin 3) : ℕ := (rd s i c1 c2 0).toNat

def re (s : Fin 18) (i : Fin 12) (c1 c2 : Fin 3) : ℕ := (rd s i c1 c2 1).toNat

def r1 (s : Fin 18) (i : Fin 12) (c1 c2 : Fin 3) : ℤ := rd s i c1 c2 2

def r2 (s : Fin 18) (i : Fin 12) (c1 c2 : Fin 3) : ℤ := rd s i c1 c2 3

def r0 (s : Fin 18) (i : Fin 12) (c1 c2 : Fin 3) : ℤ := rd s i c1 c2 4

def rg (s : Fin 18) (i : Fin 12) (c1 c2 : Fin 3) : ℤ := rd s i c1 c2 5

def ruleOK (s : Fin 18) (i : Fin 12) (c1 c2 : Fin 3) : Bool :=
  if rk s i c1 c2 = 0 then
    decide (re s i c1 c2 < 102 ∧ srcv (re s i c1 c2) = s.val ∧ dlvN (re s i c1 c2) i.val + 1 ≤ 8 ∧
      dlvN (re s i c1 c2) (nxt i).val + 1 ≤ c1.val + 8 ∧ dlvN (re s i c1 c2) (prv i).val + 1 ≤ c2.val + 8)
  else if rk s i c1 c2 = 1 then
    decide (c1.val ≤ 1 ∧ c2.val ≤ 1 ∧ 0 < r0 s i c1 c2 ∧
      r1 s i c1 c2 * (Ac i - Ac (nxt i)) + r2 s i c1 c2 * (Ac i - Ac (prv i)) = r0 s i c1 c2 * Ac i ∧
      r1 s i c1 c2 * (Bc i - Bc (nxt i)) + r2 s i c1 c2 * (Bc i - Bc (prv i)) = r0 s i c1 c2 * Bc i ∧
      r1 s i c1 c2 * ((c1.val : ℤ) - (Cc s i - Cc s (nxt i))) +
        r2 s i c1 c2 * ((c2.val : ℤ) - (Cc s i - Cc s (prv i))) + r0 s i c1 c2 * Cc s i ≤ r0 s i c1 c2 * 29)
  else if rk s i c1 c2 = 2 then
    decide (c1.val ≤ 1 ∧ rg s i c1 c2 ∣ Ac i - Ac (nxt i) ∧ rg s i c1 c2 ∣ Bc i - Bc (nxt i) ∧
      ¬ rg s i c1 c2 ∣ (c1.val : ℤ) - (Cc s i - Cc s (nxt i)))
  else if rk s i c1 c2 = 3 then
    decide (c2.val ≤ 1 ∧ rg s i c1 c2 ∣ Ac i - Ac (prv i) ∧ rg s i c1 c2 ∣ Bc i - Bc (prv i) ∧
      ¬ rg s i c1 c2 ∣ (c2.val : ℤ) - (Cc s i - Cc s (prv i)))
  else false

theorem tables_ok : farOK = true ∧ farCOK = true ∧ dlOK = true ∧ (∀ s i c1 c2, ruleOK s i c1 c2 = true) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  have h : ∀ q : ℕ, q < 3 → ∀ s : Fin 18, s.val / 6 = q → ∀ i c1 c2, ruleOK s i c1 c2 = true := by
    intro q hq
    interval_cases q <;> decide +kernel
  exact fun s => h _ (by have := s.isLt; omega) s rfl

theorem far_cert (s : Fin 18) (i j : Fin 12) (hij : nonadj i j) : farCert s i j := by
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

theorem edge_at (p : ℕ) (hp : p < 102) :
    srcv p = (OMA.S_oeis_a314259.E.getD p (0, 0, 0, 0)).1.val ∧ ∀ j, dlv p j = dl (OMA.S_oeis_a314259.E.getD p (0, 0, 0, 0)) j := by
  have h := tables_ok.2.2.1
  unfold dlOK at h
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h p hp
  refine ⟨h1.symm, fun j => ?_⟩
  have hN := congrArg (Nat.cast : ℕ → ℤ) (h5 j.val j.isLt)
  push_cast at hN
  generalize OMA.S_oeis_a314259.E.getD p (0, 0, 0, 0) = e at h1 h2 h3 h4 ⊢
  obtain ⟨s1, s2, dx, dy⟩ := e
  simp only at h1 h2 h3 h4
  have ex : dx = (dxv p : ℤ) - 1 := by omega
  have ey : dy = (dyv p : ℤ) - 1 := by omega
  subst ex ey
  simp only [dlv, dl, Ac_eq, Bc_eq, Cc_eq, h1, h2]
  linear_combination hN

theorem edge_tab (p : ℕ) (hp : p < 102) :
    (OMA.S_oeis_a314259.E.getD p (0, 0, 0, 0)).1.val = srcv p ∧ (OMA.S_oeis_a314259.E.getD p (0, 0, 0, 0)).2.1.val = dstv p ∧
      (OMA.S_oeis_a314259.E.getD p (0, 0, 0, 0)).2.2.1 + 1 = (dxv p : ℤ) ∧ (OMA.S_oeis_a314259.E.getD p (0, 0, 0, 0)).2.2.2 + 1 = (dyv p : ℤ) := by
  have h := tables_ok.2.2.1
  unfold dlOK at h
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact (h p hp).1

theorem point_contra (x y : ℤ) (s : Fin 18) (i : Fin 12) (c1 c2 : ℤ) (u1 u2 u0 : ℤ) (hu0 : 0 < u0)
    (ha : u1 * (Ac i - Ac (nxt i)) + u2 * (Ac i - Ac (prv i)) = u0 * Ac i)
    (hb : u1 * (Bc i - Bc (nxt i)) + u2 * (Bc i - Bc (prv i)) = u0 * Bc i)
    (hc : u1 * (c1 - (Cc s i - Cc s (nxt i))) + u2 * (c2 - (Cc s i - Cc s (prv i))) + u0 * Cc s i ≤ u0 * 29)
    (e1 : pot (x, y, s) i - pot (x, y, s) (nxt i) = c1) (e2 : pot (x, y, s) i - pot (x, y, s) (prv i) = c2)
    (hF : 29 < pot (x, y, s) i) : False := by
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

theorem far_step (s : Fin 18) (i : Fin 12) (x y : ℤ) (h : F (x, y, s) = pot (x, y, s) i)
    (hF : 29 < F (x, y, s)) : ∃ w, OMA.S_oeis_a314259.G.Adj (x, y, s) w ∧ F w + 1 = F (x, y, s) := by
  have p1 : 0 ≤ pot (x, y, s) i - pot (x, y, s) (nxt i) := by have := le_F (x, y, s) (nxt i); omega
  have p2 : 0 ≤ pot (x, y, s) i - pot (x, y, s) (prv i) := by have := le_F (x, y, s) (prv i); omega
  have hv := tables_ok.2.2.2 s i (scl (pot (x, y, s) i - pot (x, y, s) (nxt i)))
    (scl (pot (x, y, s) i - pot (x, y, s) (prv i)))
  have q1 := scl_le _ p1
  have q2 := scl_le _ p2
  unfold ruleOK at hv
  split_ifs at hv with k0 k1 k2 k3
  · simp only [decide_eq_true_eq] at hv
    obtain ⟨hlen, hsrc, hdi, hdn, hdp⟩ := hv
    have hdi := dlv_neg _ _ hdi
    have hdn := dlv_le _ _ _ hdn
    have hdp := dlv_le _ _ _ hdp
    obtain ⟨hs0, hdl⟩ := edge_at _ hlen
    have hmem : OMA.S_oeis_a314259.E.getD (re s i (scl (pot (x, y, s) i - pot (x, y, s) (nxt i)))
        (scl (pot (x, y, s) i - pot (x, y, s) (prv i)))) (0, 0, 0, 0) ∈ OMA.S_oeis_a314259.E := by
      rw [List.getD_eq_getElem _ _ hlen]
      exact List.getElem_mem hlen
    rw [hdl] at hdi hdn hdp
    rw [hs0] at hsrc
    generalize OMA.S_oeis_a314259.E.getD (re s i (scl (pot (x, y, s) i - pot (x, y, s) (nxt i)))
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

theorem far_desc (v : V) (hF : 29 < F v) : ∃ w, OMA.S_oeis_a314259.G.Adj v w ∧ F w + 1 = F v := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨i, hi⟩ := exists_F (x, y, s)
  exact far_step s i x y hi hF

theorem farkas_ub (x y : ℤ) (s : Fin 18) (a1 a2 a3 : Fin 12) (t l1 l2 l3 px py q lq : ℤ)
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

theorem box_c0 : ∀ s : Fin 18, 0 < 0 * (Cc s 0 - 29) + 1 * (Cc s 6 - 29) + 0 * (Cc s 0 - 29) + 4 * 9 := by
  decide +kernel

theorem box_c1 : ∀ s : Fin 18, 0 < 0 * (Cc s 0 - 29) + 1 * (Cc s 0 - 29) + 0 * (Cc s 0 - 29) + 4 * 9 := by
  decide +kernel

theorem box_c2 : ∀ s : Fin 18, 0 < 0 * (Cc s 0 - 29) + 1 * (Cc s 10 - 29) + 0 * (Cc s 0 - 29) + 4 * 9 := by
  decide +kernel

theorem box_c3 : ∀ s : Fin 18, 0 < 0 * (Cc s 0 - 29) + 1 * (Cc s 4 - 29) + 0 * (Cc s 0 - 29) + 4 * 9 := by
  decide +kernel

theorem box_c4 : ∀ s : Fin 18, 0 < 1 * (Cc s 0 - (-1)) + 1 * (Cc s 6 - (-1)) + 0 * (Cc s 0 - (-1)) + 0 * 0 := by
  decide +kernel

theorem near_box (x y : ℤ) (s : Fin 18) (hF : F (x, y, s) ≤ 29) :
    -8 ≤ x ∧ x ≤ 8 ∧ -8 ≤ y ∧ y ≤ 8 := by
  have u := fun k => (le_F (x, y, s) k).trans hF
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hc
  · exact farkas_ub x y s 0 6 0 29 0 1 0 1 0 9 4 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, box_c0 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 0 0 0 29 0 1 0 (-1) 0 9 4 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, box_c1 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 0 10 0 29 0 1 0 0 1 9 4 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, box_c2 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 0 4 0 29 0 1 0 0 (-1) 9 4 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, box_c3 s⟩ (u _) (u _) (u _) (by omega)

theorem F_nonneg (v : V) : 0 ≤ F v := by
  obtain ⟨x, y, s⟩ := v
  by_contra hc
  have u := fun k => (le_F (x, y, s) k).trans (show F (x, y, s) ≤ -1 by omega)
  exact farkas_ub x y s 0 6 0 (-1) 1 1 0 0 0 0 0 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, box_c4 s⟩ (u _) (u _) (u _) (by norm_num)

def hint (a b s : ℕ) : ℕ := 16587433957558063962986041134122977077202265516996732517860542136190499966941778106007615866741879930346069247654384643213181992896103198456379730783193057501618650256798109054626419149837089910669611794802386885625557267203808853211973958100437746057531705375186949454610721373435867745010171291840167528807843166884317898011007319794947248912879612228616876997084709129764496113458998342272498623603777668252146698206202110360942378764026444050924949934585640167077260250424948699037830938663906139962480973596466909352262126925461760575258795182865448747210706400210653692410023285378546020435591134883175624606273600728225130479115238225519211745938486019813002672988092586541236354725414158370871417958737854550349963279237676436639355572615511789657072826792583521229494139486424461500662841997749368709523911196788427479228581084833856267060740851745366545890283422713123263237412812992850125310427062580139312930822963737361631137925571753359279006038172461282438967346573197028395629350318102337622707945039333874829575502191219122972023706650286826513196734400127356891986833719200010960297665831042398048823094103571752135603149081395445306380895547523079999336533910316429854171850924401988772132651130777492750195251279450309761683362965102701710115390933874061081806835302786411394509844437795949752020512242601448103583853755481581739141917474752179265666111336445259073446062878062744257017963852619679018250180314720744636309719924866025460949474864379983877905945903826900226937665008898745960313342283346961020852029522552470261709191568357732192949457563971753623566062707827030567904797344679437328851221658633976943496689451884821378575748358633722653783179688570483343806245784566170167853213527556122051481007219534952381227948693849821579371946691349241686975486353116628197437006005946718906114293888295181730186193045683643635582768914535920195501989094075036014586870274749332116925096587830369101960894313667797404272263813012485444013923825217985492788360886824873811447602375791066125805956337387816111539312461259317595858381672798110473259050740511941921569352539853954916452931981106164945915601308760131947312008633669786242815703214141609329744256676814190108126094498578960418138174736729462383096481869960492636913993655648194993701606983982195514369890087120413516102333395044670091218280536000627476678326349501171581292541583445390410702129543550795897443613822435028897880202903790574406085250002376268716625544751063816381011741524685920935268341944745162557865863794615708793008530781815423164542154406460381132179533917233376428106553582097021027657165522194944797759865307207812987421761681638501394128140864122214141958425508218364694760226036824081392321893556097612221115672385463430266747938177979508445815651711201026451488482720522736073565813723532233139249662367474271218339613500163656079542367511430006982362206326709112205644841838055357253602615803663683738352359002833285097507837554752500358398468267871419895120864956844297491362780533902621160192381765972961451435133897815330089538240337880047969673623253835225819950433941854998640479302349621505237442608348217962869891354503021727815552133337630211408307530257001711413463131215312439855631478811792123210381336688742455032851135612420076784600576567699530026016639311613413988847602089310124591556247653295521374233907961281779201926830576313050216784957395049170244114702189069593010225895300068227961011909914654264876593808848969416677745480883806961076935252182527270398737510308499237302491599685502025425674967909072568735030403163378494244873132056011366092530887064816310204275231940509218761523268612091935335436320333744447965730354794401789207954950049749177520002387988185690625780981198257929124108622414634773759283272732311340480802223132395276113970771787393910191990514803522973851922150338689187033975410497283989308094677357798746817150278142249099239774241701647591212151313468884313167296119575553256442654750660954957742481365879120286925967022110498700914742700804421071324141496874017742814495466279081872609848479875401523556204146893797388012366991257940499544732524300748765784198598550830104586083970820319778242902365343868242934630717611388064057106970884996305468275298023483221480371026335652423195866227402582220333748690262231493670996249349345921471611580529423651907775427584037910141760433972489375980255583621534692697895191491850173148238671230567444043607020397330155575793088949360627690684309433459811249904978885285228867279460011356083135149058486983717866987261494566398591254018481349408894610122303334469911572609343775258096950160354864618098561737147567248523085830262449111639077806058221717755937039098238147795468007462966109095807943006861581951182600523192631256183420729756373744420250114162658777726108666772527043159308590802817594565604110710235135956234598503522523293187450538924659984309561339922132012706884657478412826596837057447830426513872309667357955067035054934697269219341249927254164827636705340612442706687699171898951006035797199815591266787951635277948672067757094531197422660314571063125755569411006599891426507682007150508652855981507088070478839886417014727384920253852400765762144912153184468778259235023579784681507571980364431869278606099847526265192955842019681014388128948604913475870975028794354639057024626652758264214184962672506315114742284655632230836204510709279756965838879226774307921870955860914675957532739175131153899761637157142948307354982441326802896872618187233080777660271417224446422191868992622595204608758740642150538882832000112730523436696088811597504152401226148286788239728032175989784619324528805482570314015876006577486426603582752173189957323596434251954639177742274994417668926892437627353489323116255982173847965974962065545281375775030288344283694194325177449923110692341013698942895219491997370289897490748232239374232566863805664865510830168617150401759694462976047830263445150750329722349106216835349335225593495512074942551714961299187461830275672219809254535421447748193799893277730988828476849165117115675421941831188400978110083028728562957515009249382068665211518170647230868519022009069629524960244908203141399096189646413747935670490362268023844638737029529200025427600272873370072439147729999361957948644538275314403954165337501055311806623609510953514142639933882405333782603356392335310671808075880359567837220436882231584557052002261970962699153933633641876172234083011999496282960805565448759164354457318238772625243037287948783045815418805356723888741782781027980219754146710773705517608532384523217772901282757906527057898934277001372351506703563279763643561574295941051400994728809745040113193742280090992037345104072637581915787887400558838419197314497033137279558343430232295391115393126896481616816856866372377151251457937954017110184549232560472751861290728125307730176760991749631522230318444806693103118405953632721726567633132435137324513175756841836015778097972877137642772464409752462096940830079127545866703550504130164071145952891127858809332541998590925096530627052487251119531979071944941248948008258251205633269510886656426530532527261133334123699746564684815329612731617352913413122564584301686968760914948215009461815048920944678515611433513609074060949237571305438475502735877843272021356606723466822453821972473653003328359095250822333362749082348515222114066941470762527394611583861477674087639613822345655281906239253867285677254897911419739405118636983280016605413771388547960902462773558369981659017396468845017513291845499345856215278786615019491332743296305472588233439694348695820779469274708331859353063357417719020377865646064244420687070691765373008503798787433875730546980676337159896595789730038981956839221517872735317704606656017002224515137115119401920044586229828727436278118108001945110219665373365462600060794695808215719898511262114452666591863759355195104909355816651585083117866762173945135897485928665474145687378355049219228482356022587850803132473222079759453632972723005810341344440929864851917722262743817282967552492436963480136890941213451834955841709984761541519489044194127344987537524071041939739227503260823628790309963607848301817246716131201579653508189567202396432698870993155662743621650401430313860502673831749919072084433727994466006053454710843035475871203665913984142233330338183374092633306874156618064519315889551663022562607811707147805627105234363914729070777432258382865665238838520828605595794371296559212948530955720545800001355445579078578712126169506995926753210615102074356157214802771848097224377418327096424157699022582081770174403142969513878710595241126611359806739065839682629555235026756016774902312718008158866363406652538296534942057413777272694445220095028475434950240761507542010478396765017943397616051354040272891434904451772850429657651955740916131161901363975113818329951227140922597370761050846052766402868744098093271931254279267722230797917915690123396724089498097370650888751402730604735683616478252288990583457244690759614010756099737758401601442400940963214115978289626934591393108011561775822985913110947746658572275219950412892640665234424407367878144576129390168550255355921759768352233149915641646232063882936232382938013522350685369829642534298427614064804532651945914553615659609319567759709952504941690381267604377372583309785779575721512849363406860455736498688082215699744374095540410183854804509684053903321532292627235613325068703597643446153628624081561703648099952460265900537507754127827297683548389583814769845402676720529769439592982131283812171327413103884339367427984492635096177591659446330986508718765616003480956355759621374435566920521009672032248760550282505506929856725131037241928053251271101525057826557401491140322602024733382971195027434491245812963012345130081854125082216347266463546668389445874024063232850580939315368942618948402205874583494004328465116783333755783841266451958144150909881266733056 >>> (7 * ((a * 17 + b) * 18 + s)) % 2 ^ 7

def fnt (a b s : ℕ) (i : Fin 12) : ℕ :=
  tgetN 128784614656425 4 i.val * a + tgetN 36289076898165 4 i.val * b + tgetN 4277062882245943525984023145039916511071039282748962977996381840751172231996192827275815297769905574934430617612147455021134301314909571524903313891659562615396107900858795597268405618058983140793206024080485332916727940540487022614569471474365711055430318567236409979974057271732816478296449475217241798660614676277390466894957511013352502025688281565464259794839192564560685903293099304832154290585272569213129266381869301224254973478449081623717878204714771301414042982428706579890753219803736932243051936601136433184 8 (s * 12 + i.val)

def FN (a b s : ℕ) : ℕ := max (max (max (max (max (max (max (max (max (max (max (fnt a b s 0) (fnt a b s 1)) (fnt a b s 2)) (fnt a b s 3)) (fnt a b s 4)) (fnt a b s 5)) (fnt a b s 6)) (fnt a b s 7)) (fnt a b s 8)) (fnt a b s 9)) (fnt a b s 10)) (fnt a b s 11)

theorem fnt_tab : ∀ s : Fin 18, ∀ i : Fin 12, (tgetN 128784614656425 4 i.val : ℤ) = Ac i + 5 ∧
    (tgetN 36289076898165 4 i.val : ℤ) = Bc i + 5 ∧
    (tgetN 4277062882245943525984023145039916511071039282748962977996381840751172231996192827275815297769905574934430617612147455021134301314909571524903313891659562615396107900858795597268405618058983140793206024080485332916727940540487022614569471474365711055430318567236409979974057271732816478296449475217241798660614676277390466894957511013352502025688281565464259794839192564560685903293099304832154290585272569213129266381869301224254973478449081623717878204714771301414042982428706579890753219803736932243051936601136433184 8 (s.val * 12 + i.val) : ℤ) = Cc s i - Ac i * 8 - Bc i * 8 + 64 := by
  decide +kernel

theorem fnt_eq (a b : ℕ) (s : Fin 18) (i : Fin 12) :
    (fnt a b s.val i : ℤ) = pot ((a : ℤ) - 8, (b : ℤ) - 8, s) i + (64 + 5 * a + 5 * b) := by
  obtain ⟨h1, h2, h3⟩ := fnt_tab s i
  simp only [fnt, pot]
  push_cast
  rw [h1, h2, h3]
  ring

theorem FN_eq (a b : ℕ) (s : Fin 18) :
    (FN a b s.val : ℤ) = F ((a : ℤ) - 8, (b : ℤ) - 8, s) + (64 + 5 * a + 5 * b) := by
  simp only [FN, F, Nat.cast_max, fnt_eq, max_add_add_right]

def nearOK : Bool :=
  (List.range 17).all fun a => (List.range 17).all fun b => (List.range 18).all fun s =>
    Nat.blt (93 + 5 * a + 5 * b) (FN a b s) || (a == 8 && b == 8 && s == 0) ||
      (Nat.blt (hint a b s) 102 && srcv (hint a b s) == s && Nat.ble 1 (a + dxv (hint a b s)) &&
        Nat.ble 1 (b + dyv (hint a b s)) &&
        FN (a + dxv (hint a b s) - 1) (b + dyv (hint a b s) - 1) (dstv (hint a b s)) + 1 + 10 ==
          FN a b s + 5 * dxv (hint a b s) + 5 * dyv (hint a b s))

theorem nearOK_eq : nearOK = true := by
  decide +kernel

theorem near_desc (v : V) (hF : F v ≤ 29) (hv : v ≠ OMA.S_oeis_a314259.v0) : ∃ w, OMA.S_oeis_a314259.G.Adj v w ∧ F w + 1 = F v := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨hx1, hx2, hy1, hy2⟩ := near_box x y s hF
  have h := nearOK_eq
  unfold nearOK at h
  simp only [List.all_eq_true, List.mem_range] at h
  have h' := h (x + 8).toNat (by omega) (y + 8).toNat (by omega) s.val s.isLt
  have ex : (((x + 8).toNat : ℕ) : ℤ) - 8 = x := by omega
  have ey : (((y + 8).toNat : ℕ) : ℤ) - 8 = y := by omega
  generalize (x + 8).toNat = a at h' ex
  generalize (y + 8).toNat = b at h' ey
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
    have hs0 : s = 0 := Fin.ext (by rw [h3]; rfl)
    subst hx0 hy0 hs0
    rfl
  · obtain ⟨e1, e2, e3, e4⟩ := edge_tab _ hlen
    have he : OMA.S_oeis_a314259.E.getD (hint a b s.val) (0, 0, 0, 0) ∈ OMA.S_oeis_a314259.E := by
      rw [List.getD_eq_getElem _ _ hlen]
      exact List.getElem_mem hlen
    rw [← e2] at hfe
    generalize OMA.S_oeis_a314259.E.getD (hint a b s.val) (0, 0, 0, 0) = e at he e1 e2 e3 e4 hfe
    obtain ⟨s1, s2, dx, dy⟩ := e
    simp only at e1 e2 e3 e4 hfe
    have hs1 : s1 = s := Fin.ext (e1.trans hs)
    have ha := adj_of_mem _ he x y
    simp only at ha
    rw [hs1] at ha
    refine ⟨_, ha, ?_⟩
    have fw := FN_eq (a + dxv (hint a b s.val) - 1) (b + dyv (hint a b s.val) - 1) s2
    have cw1 : (((a + dxv (hint a b s.val) - 1 : ℕ) : ℤ)) - 8 = x + dx := by omega
    have cw2 : (((b + dyv (hint a b s.val) - 1 : ℕ) : ℤ)) - 8 = y + dy := by omega
    rw [cw1, cw2] at fw
    have cf := congrArg (Nat.cast : ℕ → ℤ) hfe
    push_cast at cf
    omega

theorem desc (v : V) (hv : v ≠ OMA.S_oeis_a314259.v0) : ∃ w, OMA.S_oeis_a314259.G.Adj v w ∧ F w + 1 = F v := by
  by_cases hF : F v ≤ 29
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
theorem dist_eq (v : V) : OMA.S_oeis_a314259.G.dist OMA.S_oeis_a314259.v0 v = (F v).toNat := by
  apply dist_eq_of_potential OMA.S_oeis_a314259.G OMA.S_oeis_a314259.v0 (fun v => (F v).toNat)
  · show (F OMA.S_oeis_a314259.v0).toNat = 0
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
def AW (i : ℕ) : ℕ := tgetN 185079609998556 4 i

def BW (i : ℕ) : ℕ := tgetN 92584072240296 4 i

def CW (s i : ℕ) : ℕ := tgetN (CcT s) 4 i

theorem A_W (i : Fin 12) : Ac i = (AW i.val : ℤ) - 8 := rfl

theorem B_W (i : Fin 12) : Bc i = (BW i.val : ℤ) - 8 := rfl

theorem C_W (s : Fin 18) (i : Fin 12) : Cc s i = (CW s.val i.val : ℤ) - 8 := rfl

def gcV (k : ℕ) : ℕ := ctabN 13089424140 3 k

def gcN (k : ℕ) : ℤ := (gcV k : ℤ)

def gc (i : Fin 12) : ℤ := gcN i.val

def ApV (k : ℕ) : ℕ := ctabN 128797549889190 4 k

def ApN (k : ℕ) : ℤ := (ApV k : ℤ) - 5

def Ap (i : Fin 12) : ℤ := ApN i.val

def BpV (k : ℕ) : ℕ := ctabN 39600496486005 4 k

def BpN (k : ℕ) : ℤ := (BpV k : ℤ) - 5

def Bp (i : Fin 12) : ℤ := BpN i.val

def alV (k : ℕ) : ℕ := ctabN 10773440667 3 k

def alN (k : ℕ) : ℤ := (alV k : ℤ) - 2

def al (i : Fin 12) : ℤ := alN i.val

def beV (k : ℕ) : ℕ := ctabN 10092131010 3 k

def beN (k : ℕ) : ℤ := (beV k : ℤ) - 2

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
def par (s : Fin 18) (i : Fin 12) (c u : ℤ) : V :=
  (al i * c + Bp i * u, be i * c - Ap i * u, s)

theorem pot_par (s : Fin 18) (i j : Fin 12) (c u : ℤ) :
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

theorem par_inj (s : Fin 18) (i : Fin 12) (c : ℤ) : Function.Injective (par s i c) := by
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
(pot_i ≤ pot_j) plus cf0 times (4 ≤ pot_i) is a contradiction, for every class. -/

def cf1V (k : ℕ) : ℕ := ctabN 3226286900114285450329974456880641307273362613418722592050764889060102686148162797527797756549427329872331433082790023729789108094225444585629917658232999411185408528465565135197017303543395742767662737123382067200 5 k

def cf2V (k : ℕ) : ℕ := ctabN 169527251156869528863329782571612802313528089240935044157613950848980279631573637883244934522039189458289026529614759555515306096278681316764428183217984090852070745582675408523552420010595867336835588373811200 5 k

def cf3V (k : ℕ) : ℕ := ctabN 491574341852494244127907178589294048834062790631989618538339437372978844474794096770082762268309356495472136084884392188531071361735689392469292894302637438782470343500288 4 k

def cf0V (k : ℕ) : ℕ := ctabN 25776897539192512661006744511465859962365275146605909717511128589389835220845971035252929781303341008612663432602276430034285120 3 k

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
def certC (s : Fin 18) (i j : Fin 12) : Prop :=
  let h := i - 1
  let k := i + 1
  0 < cf1 i j * (Cc s h - Cc s i + (if h < i then 1 else 0)) +
    cf2 i j * (Cc s k - Cc s i + (if k < i then 1 else 0)) + cf3 i j * (Cc s i - Cc s j) +
    cf0 i j * (18 - Cc s i)

/-- j is i or a neighbour of i around the growth polygon. -/
def nearB (i j : ℕ) : Bool := Nat.beq j i || Nat.beq j (nextF i) || Nat.beq j (prevF i)

/-- certG in natural numbers: Ac = AW - 8, Bc = BW - 8, the negative terms moved across. -/
def certGN (i j : ℕ) : Bool :=
  Nat.beq (Nat.add (Nat.add (Nat.add (Nat.mul (cf1V (Nat.add j (Nat.mul 12 i))) (AW (prevF i))) (Nat.mul (cf2V (Nat.add j (Nat.mul 12 i))) (AW (nextF i)))) (Nat.mul (cf3V (Nat.add j (Nat.mul 12 i))) (AW i))) (Nat.mul (cf0V (Nat.add j (Nat.mul 12 i))) 8))
      (Nat.add (Nat.mul (Nat.add (Nat.add (cf1V (Nat.add j (Nat.mul 12 i))) (cf2V (Nat.add j (Nat.mul 12 i)))) (cf0V (Nat.add j (Nat.mul 12 i)))) (AW i)) (Nat.mul (cf3V (Nat.add j (Nat.mul 12 i))) (AW j))) &&
    Nat.beq (Nat.add (Nat.add (Nat.add (Nat.mul (cf1V (Nat.add j (Nat.mul 12 i))) (BW (prevF i))) (Nat.mul (cf2V (Nat.add j (Nat.mul 12 i))) (BW (nextF i)))) (Nat.mul (cf3V (Nat.add j (Nat.mul 12 i))) (BW i))) (Nat.mul (cf0V (Nat.add j (Nat.mul 12 i))) 8))
      (Nat.add (Nat.mul (Nat.add (Nat.add (cf1V (Nat.add j (Nat.mul 12 i))) (cf2V (Nat.add j (Nat.mul 12 i)))) (cf0V (Nat.add j (Nat.mul 12 i)))) (BW i)) (Nat.mul (cf3V (Nat.add j (Nat.mul 12 i))) (BW j)))

/-- certC in natural numbers: Cc = CW - 8, the negative terms moved across. -/
def certCN (s i j : ℕ) : Bool :=
  Nat.blt (Nat.add (Nat.mul (Nat.add (Nat.add (cf1V (Nat.add j (Nat.mul 12 i))) (cf2V (Nat.add j (Nat.mul 12 i)))) (cf0V (Nat.add j (Nat.mul 12 i)))) (CW s i)) (Nat.mul (cf3V (Nat.add j (Nat.mul 12 i))) (CW s j)))
    (Nat.add (Nat.add (Nat.add (Nat.mul (cf1V (Nat.add j (Nat.mul 12 i))) (Nat.add (CW s (prevF i)) (ehV i))) (Nat.mul (cf2V (Nat.add j (Nat.mul 12 i))) (Nat.add (CW s (nextF i)) (ekV i)))) (Nat.mul (cf3V (Nat.add j (Nat.mul 12 i))) (CW s i))) (Nat.mul (cf0V (Nat.add j (Nat.mul 12 i))) 26))

def certGK : PLift ((allR 12 fun i => allR 12 fun j => nearB i j || certGN i j) = true) :=
  ⟨by decide +kernel⟩

/-- The constant parts of the certificates for class s. -/
noncomputable def certS (s : ℕ) : Bool := allR 12 fun i => allR 12 fun j => nearB i j || certCN s i j

/-! The constant parts, checked by the kernel in pieces of consecutive classes. -/

def certCK0 : PLift (allI 0 18 certS = true) :=
  ⟨by decide +kernel⟩

theorem cert_ok (s : ℕ) (hs : s < 18) : certS s = true := by
  exact allI_get _ _ _ certCK0.down s (by omega) (by omega)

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
theorem certC_ok (s : Fin 18) (i j : Fin 12) (e1 : j ≠ i - 1) (e2 : j ≠ i) (e3 : j ≠ i + 1) :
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
def lev (s : Fin 18) (i : Fin 12) (n : ℤ) : ℤ := (n - Cc s i) / gc i

theorem lev_mul (s : Fin 18) (i : Fin 12) (n : ℤ) (hd : (n - Cc s i) % gc i = 0) :
    gc i * lev s i n = n - Cc s i :=
  Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hd)

/-- The bound R in Dm i j * u ≤ R that says pot_j ≤ n - [j < i] on the piece (s, i). -/
def Rb (s : Fin 18) (i j : Fin 12) (n : ℤ) : ℤ :=
  n - (if j < i then 1 else 0) - ka i j * lev s i n - Cc s j

def hi (s : Fin 18) (i : Fin 12) (n : ℤ) : ℤ := Rb s i (i - 1) n / Dm i (i - 1)

def lo (s : Fin 18) (i : Fin 12) (n : ℤ) : ℤ := -(Rb s i (i + 1) n / (-Dm i (i + 1)))

theorem pot_le_iff (s : Fin 18) (i j : Fin 12) (n u : ℤ) :
    pot (par s i (lev s i n) u) j ≤ n - (if j < i then 1 else 0) ↔ Dm i j * u ≤ Rb s i j n := by
  rw [pot_par, Rb]
  constructor <;> intro h <;> linarith

theorem le_hi_iff (s : Fin 18) (i : Fin 12) (n u : ℤ) :
    u ≤ hi s i n ↔ Dm i (i - 1) * u ≤ Rb s i (i - 1) n := by
  rw [hi, Int.le_ediv_iff_mul_le (orient i).1, mul_comm]

theorem lo_le_iff (s : Fin 18) (i : Fin 12) (n u : ℤ) :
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

theorem pot_par_self (s : Fin 18) (i : Fin 12) (n u : ℤ) (hd : (n - Cc s i) % gc i = 0) :
    pot (par s i (lev s i n) u) i = n := by
  rw [pot_par, ka_self, Dm_self, lev_mul s i n hd]
  ring

/-- From n = 4 on, the points of the interval [lo, hi] are the piece. -/
theorem par_piece (s : Fin 18) (i : Fin 12) (n u : ℤ) (hn : 18 ≤ n)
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
  exact farkas4 (par s i (lev s i n) u) (i - 1) i (i + 1) j _ _ 18 _ _ _ _ ⟨c1, c2, c3, c0⟩ cx cy cc
    (by rw [hi']; exact hh) (by rw [hi']; exact hk) f3 (by rw [hi']; exact hn)

/-- The class constants lie in [-7, 7]. -/
def cbK : PLift ((allR 18 fun s => allR 12 fun i => Nat.ble (CW s i) 15 && Nat.ble 8 (Nat.add (CW s i) 7)) = true) :=
  ⟨by decide +kernel⟩

theorem Cbound (s : Fin 18) (j : Fin 12) : -7 ≤ Cc s j ∧ Cc s j ≤ 7 := by
  have h := (allR_iff _ _).1 ((allR_iff _ _).1 cbK.down s.val s.isLt) j.val j.isLt
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at h
  rw [C_W]
  omega

/-- The box that holds the sphere F = n. -/
noncomputable def Bx (n : ℤ) : Finset V :=
  Finset.Icc (-(1 * n + 7)) (1 * n + 7) ×ˢ
    (Finset.Icc (-(1 * n + 7)) (1 * n + 7) ×ˢ Finset.univ)

/-! Weighted pairs of facets whose gradients add up to a multiple of an axis direction. -/

def box_pairsK : PLift (0 * Ac 0 + 1 * Ac 0 = 4 ∧ 0 * Bc 0 + 1 * Bc 0 = 0 ∧
    0 * Ac 0 + 1 * Ac 6 = (-4) ∧ 0 * Bc 0 + 1 * Bc 6 = 0 ∧
    0 * Ac 0 + 1 * Ac 4 = 0 ∧ 0 * Bc 0 + 1 * Bc 4 = 4 ∧
    0 * Ac 0 + 1 * Ac 10 = 0 ∧ 0 * Bc 0 + 1 * Bc 10 = (-4)) :=
  ⟨by decide +kernel⟩

theorem box_pairs : 0 * Ac 0 + 1 * Ac 0 = 4 ∧ 0 * Bc 0 + 1 * Bc 0 = 0 ∧
    0 * Ac 0 + 1 * Ac 6 = (-4) ∧ 0 * Bc 0 + 1 * Bc 6 = 0 ∧
    0 * Ac 0 + 1 * Ac 4 = 0 ∧ 0 * Bc 0 + 1 * Bc 4 = 4 ∧
    0 * Ac 0 + 1 * Ac 10 = 0 ∧ 0 * Bc 0 + 1 * Bc 10 = (-4) := box_pairsK.down

theorem coord_le (x y : ℤ) (s : Fin 18) :
    4 * x ≤ 1 * F (x, y, s) + 7 ∧
    4 * (-x) ≤ 1 * F (x, y, s) + 7 ∧
    4 * y ≤ 1 * F (x, y, s) + 7 ∧
    4 * (-y) ≤ 1 * F (x, y, s) + 7 := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := box_pairs
  have e0 : 0 * pot (x, y, s) 0 + 1 * pot (x, y, s) 0 =
      4 * x + 0 * Cc s 0 + 1 * Cc s 0 := by
    simp only [pot]; linear_combination x * p1 + y * p2
  have q0 := le_F (x, y, s) 0
  have r0 := le_F (x, y, s) 0
  have k0 := Cbound s 0
  have l0 := Cbound s 0
  have e1 : 0 * pot (x, y, s) 0 + 1 * pot (x, y, s) 6 =
      4 * (-x) + 0 * Cc s 0 + 1 * Cc s 6 := by
    simp only [pot]; linear_combination x * p3 + y * p4
  have q1 := le_F (x, y, s) 0
  have r1 := le_F (x, y, s) 6
  have k1 := Cbound s 0
  have l1 := Cbound s 6
  have e2 : 0 * pot (x, y, s) 0 + 1 * pot (x, y, s) 4 =
      4 * y + 0 * Cc s 0 + 1 * Cc s 4 := by
    simp only [pot]; linear_combination x * p5 + y * p6
  have q2 := le_F (x, y, s) 0
  have r2 := le_F (x, y, s) 4
  have k2 := Cbound s 0
  have l2 := Cbound s 4
  have e3 : 0 * pot (x, y, s) 0 + 1 * pot (x, y, s) 10 =
      4 * (-y) + 0 * Cc s 0 + 1 * Cc s 10 := by
    simp only [pot]; linear_combination x * p7 + y * p8
  have q3 := le_F (x, y, s) 0
  have r3 := le_F (x, y, s) 10
  have k3 := Cbound s 0
  have l3 := Cbound s 10
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem mem_Bx (v : V) (n : ℤ) (h : F v ≤ n) : v ∈ Bx n := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨b1, b2, b3, b4⟩ := coord_le x y s
  have h0 := F_nonneg (x, y, s)
  simp only [Bx, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true]
  omega

/-- The piece of the sphere F = n with class s and first maximal facet i. -/
noncomputable def PF (s : Fin 18) (i : Fin 12) (n : ℤ) : Finset V :=
  (Bx n).filter (fun v => v.2.2 = s ∧ F v = n ∧ fi v = i)

theorem piece_eq (s : Fin 18) (i : Fin 12) (n : ℤ) (hn : 18 ≤ n) :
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
def inner (s : Fin 18) (i : Fin 12) (n : ℤ) : ℤ :=
  if (n - Cc s i) % gc i = 0 then hi s i n + 1 - lo s i n else 0

theorem card_piece (s : Fin 18) (i : Fin 12) (n : ℤ) (hn : 18 ≤ n) :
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

theorem cnt_eq_sum (n : ℤ) : cnt n = ∑ p : Fin 18 × Fin 12, (PF p.1 p.2 n).card := by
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
def S (n : ℤ) : ℤ := ∑ p : Fin 18 × Fin 12, inner p.1 p.2 n

/-! Shifting n by 24 = gc i * Lq i moves each quotient of a piece length by an integer. -/

def LqV (k : ℕ) : ℕ := ctabN 872298381784652550 5 k

def LqN (k : ℕ) : ℤ := (LqV k : ℤ)

def Lq (i : Fin 12) : ℤ := LqN i.val

def mhV (k : ℕ) : ℕ := ctabN 7752634535181 4 k

def mhN (k : ℕ) : ℤ := (mhV k : ℤ) - 9

def mh (i : Fin 12) : ℤ := mhN i.val

def mkV (k : ℕ) : ℕ := ctabN 236192345280720 4 k

def mkN (k : ℕ) : ℤ := (mkV k : ℤ) - 3

def mk (i : Fin 12) : ℤ := mkN i.val

def shift_okK : PLift (∀ i : Fin 12, (24 : ℤ) = gc i * Lq i ∧ 24 - ka i (i - 1) * Lq i = Dm i (i - 1) * mh i ∧ 24 - ka i (i + 1) * Lq i = (-Dm i (i + 1)) * mk i) :=
  ⟨by decide +kernel⟩

theorem shift_ok : ∀ i : Fin 12, (24 : ℤ) = gc i * Lq i ∧ 24 - ka i (i - 1) * Lq i = Dm i (i - 1) * mh i ∧ 24 - ka i (i + 1) * Lq i = (-Dm i (i + 1)) * mk i := shift_okK.down

theorem inner_shift (s : Fin 18) (i : Fin 12) (n : ℤ) :
    inner s i (n + 24) = inner s i n + (if (n - Cc s i) % gc i = 0 then mh i + mk i else 0) := by
  obtain ⟨e0, e1, e2⟩ := shift_ok i
  have hg := (prim i).2.2.1
  have hx : n + 24 - Cc s i = (n - Cc s i) + gc i * Lq i := by linear_combination e0
  have hm : (n + 24 - Cc s i) % gc i = (n - Cc s i) % gc i := by
    rw [hx, Int.add_mul_emod_self_left]
  have hl : lev s i (n + 24) = lev s i n + Lq i := by
    rw [lev, lev, hx, Int.add_mul_ediv_left _ _ (ne_of_gt hg)]
  have r1 : Rb s i (i - 1) (n + 24) = Rb s i (i - 1) n + Dm i (i - 1) * mh i := by
    rw [← e1]; simp only [Rb, hl]; ring
  have r2 : Rb s i (i + 1) (n + 24) = Rb s i (i + 1) n + (-Dm i (i + 1)) * mk i := by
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
  ∑ q : Fin 18 × Fin 12, (if (n - Cc q.1 q.2) % gc q.2 = 0 then mh q.2 + mk q.2 else 0)

theorem S_shift (n : ℤ) : S (n + 24) = S n + Gs n := by
  simp only [S, Gs, inner_shift, Finset.sum_add_distrib]

theorem Gs_periodic (x q : ℤ) : Gs (x + 24 * q) = Gs x := by
  simp only [Gs]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have e : x + 24 * q - Cc r.1 r.2 = (x - Cc r.1 r.2) + gc r.2 * (Lq r.2 * q) := by
    linear_combination q * (shift_ok r.2).1
  rw [e, Int.add_mul_emod_self_left]

/-! ## The period in natural numbers

On the line of facet i a piece length is (uh i c + vh)/dh i + (uk i c + vk)/dk i + 1 at level c. From
the window start, n = 4 + r with r < 24: the level is QQ - 0 + tauN with tauN = (PP + r) / gc i, on
the levels with gc i ∣ PP + r, and the two numerators plus dh i WH, dk i WK are the natural numbers
numH, numK (`piece_facts`, `inner_nat`). -/

def uhPV (k : ℕ) : ℕ := ctabN 139298 2 k

def uhMV (k : ℕ) : ℕ := ctabN 14470604 2 k

def ukPV (k : ℕ) : ℕ := ctabN 44705159720 3 k

def ukMV (k : ℕ) : ℕ := ctabN 325 1 k

def dhV (k : ℕ) : ℕ := ctabN 144600870388611 4 k

def dkV (k : ℕ) : ℕ := ctabN 214141746987714 4 k

def mhkV (k : ℕ) : ℕ := ctabN 4095 1 k

def uh (i : Fin 12) : ℤ := (uhPV i.val : ℤ) - uhMV i.val

def uk (i : Fin 12) : ℤ := (ukPV i.val : ℤ) - ukMV i.val

def dh (i : Fin 12) : ℤ := dhV i.val

def dk (i : Fin 12) : ℤ := dkV i.val

def tab_facetK : PLift (∀ i : Fin 12, uh i = gc i - ka i (i - 1) ∧ dh i = Dm i (i - 1) ∧ uk i = gc i - ka i (i + 1) ∧ dk i = -Dm i (i + 1) ∧ (mhkV i.val : ℤ) = mh i + mk i) :=
  ⟨by decide +kernel⟩

theorem tab_facet : ∀ i : Fin 12, uh i = gc i - ka i (i - 1) ∧ dh i = Dm i (i - 1) ∧ uk i = gc i - ka i (i + 1) ∧ dk i = -Dm i (i + 1) ∧ (mhkV i.val : ℤ) = mh i + mk i := tab_facetK.down

def PP (s i : ℕ) : ℕ := ctabN 129979513060681540208144639730454321118534109578595024059907894678326815605947254008792468290128636475645387240382115296690971170 2 (Nat.add i (Nat.mul 12 s))

def QQ (s i : ℕ) : ℕ := ctabN 7358499123604795675615017826518098229841484740448737969962812529022720497489477716049185216829885855171484017628515094238680808403116100455999318054147299370104559012347800389915253884357492059320867679106386216761129123986789015627788602113354326929100754038072309609723916952735180833414033711422724830207792995348832129604 5 (Nat.add i (Nat.mul 12 s))

def AH (s i : ℕ) : ℕ := ctabN 24219655798210554772599406912433849842301659588586049156889797041246883656075471547879842686999247222919368247659673529592855554234433943348296434249156308547093824575425985461713606876418729316510339022527898220757680756717323477978916534314360699341094590232 4 (Nat.add i (Nat.mul 12 s))

def AK (s i : ℕ) : ℕ := ctabN 97681564337742302760169383295602113024884228936718118810880940635992666248325502649609462753673320168106716137403791800679233707278784899980323316144126615990689936849349164035660563318460748043102141088352789866022027568350173502610307983085986519810324893115705063978765594408147469254701245388733316973931414902966151695633145270135102451048283733646709142977179385047174775323080073764159105983350254788217785419771485025935153399310831189983238302976 7 (Nat.add i (Nat.mul 12 s))

def WH (s i : ℕ) : ℕ := ctabN 6534595328781998311488762151452932694043960385402820344632154243727151988673524647082635917275826318802704876413283395181424357686120296471986693917715775525111656851095455125927656853054711814610372151968437668656299625762183785289104969176243791019601119555852996114352238857782541410871953927114102450776132082571678319104 5 (Nat.add i (Nat.mul 12 s))

def WK (s i : ℕ) : ℕ := ctabN 1733197226776859212543734094402741564291025063581775340958433060392544851224496012083623332233215105450423065546902472657287967784487129158527732034257336848338451994803996613355468374670573893 3 (Nat.add i (Nat.mul 12 s))

/-- The constants of every piece at the window start, a natural-number check. -/
noncomputable def pieceOK : Bool :=
  allR 18 fun s => allR 12 fun i =>
    Nat.blt (PP s i) (gcV i) &&
    Nat.beq 26 (Nat.add (Nat.add (Nat.mul (gcV i) (QQ s i)) (PP s i)) (CW s i)) &&
    Nat.beq (Nat.add (Nat.add (Nat.add (Nat.add (AH s i) (Nat.mul (uhMV i) (QQ s i))) (CW s (prevF i))) (ehV i)) (Nat.mul (uhMV i) (LqV i)))
      (Nat.add (Nat.add (Nat.mul (uhPV i) (QQ s i)) (CW s i)) (Nat.mul (dhV i) (WH s i))) &&
    Nat.beq (Nat.add (Nat.add (Nat.add (Nat.add (AK s i) (Nat.mul (ukMV i) (QQ s i))) (CW s (nextF i))) (ekV i)) (Nat.mul (ukMV i) (LqV i)))
      (Nat.add (Nat.add (Nat.mul (ukPV i) (QQ s i)) (CW s i)) (Nat.mul (dkV i) (WK s i)))

def pieceOK_eqK : PLift (pieceOK = true) :=
  ⟨by decide +kernel⟩

theorem pieceOK_eq : pieceOK = true := pieceOK_eqK.down

theorem piece_facts (s : Fin 18) (i : Fin 12) :
    PP s.val i.val < gcV i.val ∧
    (18 : ℤ) - Cc s i = gc i * ((QQ s.val i.val : ℤ) - 0) + PP s.val i.val ∧
    (AH s.val i.val : ℤ) = uh i * ((QQ s.val i.val : ℤ) - 0) +
      (Cc s i - Cc s (i - 1) - (if i - 1 < i then 1 else 0)) + dh i * WH s.val i.val -
      (uhMV i.val : ℤ) * LqV i.val ∧
    (AK s.val i.val : ℤ) = uk i * ((QQ s.val i.val : ℤ) - 0) +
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

/-- Piece (s, i) at n = 4 + r: the level step, whether the level has points, the two numerators
shifted by WH and WK, and the length plus WH + WK. -/
def tauN (s i r : ℕ) : ℕ := Nat.div (Nat.add (PP s i) r) (gcV i)

def divN (s i r : ℕ) : Bool := Nat.beq (Nat.mod (Nat.add (PP s i) r) (gcV i)) 0

def numH (s i r : ℕ) : ℕ :=
  Nat.add (Nat.add (AH s i) (Nat.mul (uhPV i) (tauN s i r))) (Nat.mul (uhMV i) (Nat.sub (LqV i) (tauN s i r)))

def numK (s i r : ℕ) : ℕ :=
  Nat.add (Nat.add (AK s i) (Nat.mul (ukPV i) (tauN s i r))) (Nat.mul (ukMV i) (Nat.sub (LqV i) (tauN s i r)))

def lenN (s i r : ℕ) : ℕ := Nat.add (Nat.add (Nat.div (numH s i r) (dhV i)) (Nat.div (numK s i r) (dkV i))) 1

def wN (s i : ℕ) : ℕ := Nat.add (WH s i) (WK s i)

/-- The length of piece (s, i) at 4 + r from its natural-number form. -/
def innerZ (s i r : ℕ) : ℤ := if divN s i r = true then (lenN s i r : ℤ) - (wN s i : ℤ) else 0

theorem ediv_shift (X : ℤ) (N W d : ℕ) (hd : 0 < d) (h : X + d * W = N) :
    X / d = ((N / d : ℕ) : ℤ) - W := by
  rw [Int.natCast_ediv, show X = (N : ℤ) + (-(W : ℤ)) * d by linear_combination h,
    Int.add_mul_ediv_right _ _ (by exact_mod_cast hd.ne')]
  ring

theorem div_nat (s : Fin 18) (i : Fin 12) (r : ℕ) :
    ((18 : ℤ) + r - Cc s i) % gc i = 0 ↔ divN s.val i.val r = true := by
  obtain ⟨-, hQ, -, -⟩ := piece_facts s i
  rw [show (18 : ℤ) + r - Cc s i = ((PP s.val i.val + r : ℕ) : ℤ) + gc i * ((QQ s.val i.val : ℤ) - 0) by
    push_cast; linear_combination hQ, Int.add_mul_emod_self_left]
  simp only [divN, Nat.beq_eq, Nat.add_eq, nmod]
  rw [show gc i = ((gcV i.val : ℕ) : ℤ) from rfl, ← Int.natCast_emod, Nat.cast_eq_zero]

theorem inner_nat (s : Fin 18) (i : Fin 12) (r : ℕ) (hr : r < 24) :
    inner s i ((18 : ℤ) + r) = innerZ s.val i.val r := by
  obtain ⟨hP, hQ, hAh, hAk⟩ := piece_facts s i
  obtain ⟨f1, f2, f3, f4, -⟩ := tab_facet i
  obtain ⟨o1, o2⟩ := orient i
  have hL : (24 : ℤ) = gc i * Lq i := (shift_ok i).1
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
      have h2 : 24 = gcV i.val * LqV i.val := by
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
    have hl : lev s i ((18 : ℤ) + r) = ((QQ s.val i.val : ℤ) - 0) + tauN s.val i.val r := by
      rw [lev, show (18 : ℤ) + r - Cc s i = gc i * (((QQ s.val i.val : ℤ) - 0) + tauN s.val i.val r) by
        linear_combination hQ + hτg, Int.mul_ediv_cancel_left _ (ne_of_gt (prim i).2.2.1)]
    have hka : ka i (i - 1) = gc i - uh i := by linarith
    have hkb : ka i (i + 1) = gc i - uk i := by linarith
    have kh : Rb s i (i - 1) ((18 : ℤ) + r) + (dhV i.val : ℤ) * (WH s.val i.val : ℤ) =
        (numH s.val i.val r : ℤ) := by
      simp only [numH, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
      push_cast [Nat.cast_sub hτ]
      rw [Rb, hl, hka]
      simp only [uh, dh] at hAh ⊢
      linear_combination hQ + hτg - hAh
    have kk : Rb s i (i + 1) ((18 : ℤ) + r) + (dkV i.val : ℤ) * (WK s.val i.val : ℤ) =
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

def dtabV (k : ℕ) : ℕ := ctabN 3298651952454275259230611380988240806016200249684055787655 8 k

def tblV (k : ℕ) : ℕ := ctabN 3298168905575889279870733681245716700512738068285556394757 8 k

def initV (k : ℕ) : ℕ := ctabN 1 1 k

/-- The step of the closed form at residue t mod 24. -/
def dv (t : ℕ) : ℕ := dtabV (t % 24)

/-- The sequence in closed form: b(n + 24) = b(n) + dv (n - 1) for n ≥ 1. -/
def b (n : ℕ) : ℕ :=
  if n < 1 then initV n else dv (n - 1) * ((n - 1) / 24) + tblV ((n - 1) % 24)

theorem b_step (n : ℕ) (hn : 1 ≤ n) : b (n + 24) = b n + dv (n - 1) := by
  rw [b, b, if_neg (show ¬ (n + 24 < 1) by omega), if_neg (show ¬ (n < 1) by omega),
    show n + 24 - 1 = n - 1 + 24 by omega, dv, dv, Nat.add_mod_right,
    Nat.add_div_right _ (by norm_num : 0 < 24)]
  ring

theorem b_shift (n : ℕ) (hn : 1 ≤ n) : b (n + 24) = b n + 1 * dv (n - 1) := by
  rw [b, b, if_neg (show ¬ (n + 24 < 1) by omega), if_neg (show ¬ (n < 1) by omega),
    show n + 24 - 1 = n - 1 + 24 * 1 by omega, dv, dv, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 24)]
  ring

/-- The window at n = 18 + r. -/
noncomputable def periodR (r : ℕ) : Bool :=
  (allR 18 fun s => allR 12 fun i => !divN s i r || Nat.ble (wN s i) (lenN s i r)) &&
    Nat.beq (sumR 18 fun s => sumR 12 fun i => cond (divN s i r) (Nat.sub (lenN s i r) (wN s i)) 0)
      (b (Nat.add 18 r)) &&
    Nat.beq (sumR 18 fun s => sumR 12 fun i => cond (divN s i r) (mhkV i) 0)
      (Nat.mul 1 (dv (Nat.add 17 r)))

def periodK0 : PLift (allI 0 24 periodR = true) :=
  ⟨by decide +kernel⟩

theorem period_facts (r : ℕ) (hr : r < 24) :
    (∀ s, s < 18 → ∀ i, i < 12 → divN s i r = true → wN s i ≤ lenN s i r) ∧
    (sumR 18 fun s => sumR 12 fun i => cond (divN s i r) (lenN s i r - wN s i) 0) = b (18 + r) ∧
    (sumR 18 fun s => sumR 12 fun i => cond (divN s i r) (mhkV i) 0) = 1 * dv (17 + r) := by
  have h : periodR r = true := by
    exact allI_get _ _ _ periodK0.down r (by omega) (by omega)
  simp only [periodR, Bool.and_eq_true, Nat.beq_eq, Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun s hs i hi hd => ?_, h2, h3⟩
  have h4 := (allR_iff _ _).1 ((allR_iff _ _).1 h1 s hs) i hi
  rw [hd] at h4
  simpa using h4

theorem innerZ_eq (s i r : ℕ) (hs : s < 18) (hi : i < 12) (hr : r < 24) :
    innerZ s i r = ((cond (divN s i r) (lenN s i r - wN s i) 0 : ℕ) : ℤ) := by
  rw [innerZ]
  cases hd : divN s i r
  · simp
  · rw [if_pos rfl, cond_true, Nat.cast_sub ((period_facts r hr).1 s hs i hi hd)]

theorem sumR2 (f : ℕ → ℕ → ℕ) :
    ((sumR 18 fun s => sumR 12 fun i => f s i : ℕ) : ℤ) = ∑ q : Fin 18 × Fin 12, (f q.1.val q.2.val : ℤ) := by
  rw [Fintype.sum_prod_type, sumR_eq, Nat.cast_sum,
    ← Fin.sum_univ_eq_sum_range (fun s => ((sumR 12 fun i => f s i : ℕ) : ℤ)) 18]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [sumR_eq, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range (fun i => (f s.val i : ℤ)) 12]

theorem S_window (r : ℕ) (hr : r < 24) : S ((18 : ℤ) + r) = b (18 + r) := by
  have h := congrArg (Nat.cast : ℕ → ℤ) (period_facts r hr).2.1
  rw [sumR2] at h
  rw [← h, S]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [inner_nat q.1 q.2 r hr, innerZ_eq _ _ _ q.1.isLt q.2.isLt hr]

theorem Gs_window (r : ℕ) (hr : r < 24) : Gs ((18 : ℤ) + r) = ((1 * dv (17 + r) : ℕ) : ℤ) := by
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

theorem inner_nonneg (s : Fin 18) (i : Fin 12) (n : ℤ) (hn : 18 ≤ n) : 0 ≤ inner s i n := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 18 + t := ⟨(n - 18).toNat, by omega⟩
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ht : t < 24
    · rw [inner_nat s i t ht, innerZ_eq _ _ _ s.isLt i.isLt ht]
      exact Nat.cast_nonneg _
    · have := ih (t - 24) (by omega) (by omega)
      have e : (18 : ℤ) + t = (18 + (t - 24 : ℕ)) + 24 := by
        push_cast [Nat.cast_sub (by omega : 24 ≤ t)]; ring
      rw [e, inner_shift]
      have hpos : 0 ≤ mh i + mk i := by
        rw [← (tab_facet i).2.2.2.2]
        exact Nat.cast_nonneg _
      split_ifs <;> linarith

theorem cnt_eq_S (n : ℤ) (hn : 18 ≤ n) : (cnt n : ℤ) = S n := by
  rw [cnt_eq_sum, S, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [card_piece p.1 p.2 n hn]
  exact Int.toNat_of_nonneg (inner_nonneg p.1 p.2 n hn)

theorem grow (n : ℕ) (hn : 18 ≤ n) : (1 : ℤ) * (dv (n - 1) : ℤ) = Gs n := by
  have hr : (n - 18) % 24 < 24 := Nat.mod_lt _ (by norm_num)
  have e1 : (n : ℤ) = ((18 : ℤ) + (((n - 18) % 24 : ℕ) : ℤ)) + 24 * (((n - 18) / 24 : ℕ) : ℤ) := by
    omega
  have e2 : dv (n - 1) = dv (17 + (n - 18) % 24) := by
    simp only [dv]
    congr 1
    omega
  rw [e1, Gs_periodic, Gs_window _ hr, e2]
  push_cast
  ring

theorem S_eq_b (n : ℕ) (hn : 18 ≤ n) : S n = b n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 42
    · obtain ⟨r, rfl⟩ : ∃ r, n = 18 + r := ⟨n - 18, by omega⟩
      push_cast
      exact S_window r (by omega)
    · have h1 := ih (n - 24) (by omega) (by omega)
      have h2 := S_shift ((n - 24 : ℕ) : ℤ)
      have h3 := b_shift (n - 24) (by omega)
      have h4 := grow (n - 24) (by omega)
      rw [show n - 24 + 24 = n by omega] at h3
      rw [show ((n - 24 : ℕ) : ℤ) + 24 = n by omega] at h2
      rw [h2, h1, h3]
      push_cast
      linarith

theorem small_box (x y : ℤ) (s : Fin 18) (h : F (x, y, s) ≤ 17) :
    -6 ≤ x ∧ x ≤ 6 ∧ -6 ≤ y ∧ y ≤ 6 := by
  obtain ⟨b1, b2, b3, b4⟩ := coord_le x y s
  omega

def PtN (i a b s : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.mul (AW i) a) 96) (Nat.mul (BW i) b)) (CW s i)

def NtN (i a b : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.mul (AW i) 6) (Nat.mul (BW i) 6)) 8) (Nat.add (Nat.mul 8 a) (Nat.mul 8 b))

theorem pot_box (a b : ℕ) (s : Fin 18) (i : Fin 12) :
    pot ((a : ℤ) - 6, (b : ℤ) - 6, s) i = (PtN i.val a b s.val : ℤ) - NtN i.val a b := by
  simp only [pot, PtN, NtN, A_W, B_W, C_W, Nat.add_eq, Nat.mul_eq]
  push_cast
  ring

noncomputable def FN (a b s : ℕ) : ℕ := maxR 12 fun i => Nat.sub (PtN i a b s) (NtN i a b)

theorem F_FN (a b : ℕ) (s : Fin 18) : F ((a : ℤ) - 6, (b : ℤ) - 6, s) = (FN a b s.val : ℤ) := by
  have h0 := F_nonneg ((a : ℤ) - 6, (b : ℤ) - 6, s)
  simp only [FN, Nat.sub_eq]
  apply le_antisymm
  · obtain ⟨k, hk⟩ := F_attained ((a : ℤ) - 6, (b : ℤ) - 6, s)
    have h1 := pot_box a b s k
    have h2 := le_maxR 12 (fun i => PtN i a b s.val - NtN i a b) k.val k.isLt
    omega
  · have h3 : (maxR 12 fun i => PtN i a b s.val - NtN i a b) ≤
        (F ((a : ℤ) - 6, (b : ℤ) - 6, s)).toNat := by
      apply maxR_le
      intro k hk
      have h1 : pot ((a : ℤ) - 6, (b : ℤ) - 6, s) ⟨k, hk⟩ = (PtN k a b s.val : ℤ) - NtN k a b :=
        pot_box a b s ⟨k, hk⟩
      have h2 := le_F ((a : ℤ) - 6, (b : ℤ) - 6, s) ⟨k, hk⟩
      omega
    omega

noncomputable def cntB (f : ℕ) : ℕ :=
  sumR 13 fun a => sumR 13 fun b => sumR 18 fun s => cond (Nat.beq (FN a b s) f) 1 0

noncomputable def smallR (f : ℕ) : Bool := Nat.beq (cntB f) (b f)

def smallK0 : PLift (allI 0 3 smallR = true) :=
  ⟨by decide +kernel⟩

def smallK1 : PLift (allI 3 3 smallR = true) :=
  ⟨by decide +kernel⟩

def smallK2 : PLift (allI 6 3 smallR = true) :=
  ⟨by decide +kernel⟩

def smallK3 : PLift (allI 9 3 smallR = true) :=
  ⟨by decide +kernel⟩

def smallK4 : PLift (allI 12 3 smallR = true) :=
  ⟨by decide +kernel⟩

def smallK5 : PLift (allI 15 3 smallR = true) :=
  ⟨by decide +kernel⟩

theorem small_eq (n : ℕ) (h1 : 0 ≤ n) (h2 : n < 18) : cntB n = b n := by
  have h : smallR n = true := by
    rcases (show n < 3 ∨ (3 ≤ n ∧ n < 6) ∨ (6 ≤ n ∧ n < 9) ∨ (9 ≤ n ∧ n < 12) ∨ (12 ≤ n ∧ n < 15) ∨ 15 ≤ n by omega) with h | h | h | h | h | h
    · exact allI_get _ _ _ smallK0.down n (by omega) (by omega)
    · exact allI_get _ _ _ smallK1.down n (by omega) (by omega)
    · exact allI_get _ _ _ smallK2.down n (by omega) (by omega)
    · exact allI_get _ _ _ smallK3.down n (by omega) (by omega)
    · exact allI_get _ _ _ smallK4.down n (by omega) (by omega)
    · exact allI_get _ _ _ smallK5.down n (by omega) (by omega)
  simpa only [smallR, Nat.beq_eq] using h

def ib (q : ℕ × ℕ × Fin 18) : V := ((q.1 : ℤ) - 6, (q.2.1 : ℤ) - 6, q.2.2)

theorem ib_inj : Function.Injective ib := by
  rintro ⟨a, b, s⟩ ⟨a', b', s'⟩ h
  simp only [ib, Prod.mk.injEq] at h
  obtain ⟨h1, h2, rfl⟩ := h
  have e1 : a = a' := by omega
  have e2 : b = b' := by omega
  rw [e1, e2]

theorem cnt_small (f : ℕ) (hf : f ≤ 17) : cnt f = cntB f := by
  have hs : {v : V | F v = (f : ℤ)} = ↑(((Finset.range 13 ×ˢ (Finset.range 13 ×ˢ Finset.univ)).filter
      (fun q : ℕ × ℕ × Fin 18 => FN q.1 q.2.1 q.2.2.val = f)).image ib) := by
    ext ⟨x, y, s⟩
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_filter, Set.mem_image, Finset.mem_product,
      Finset.mem_range, Finset.mem_univ, and_true, Prod.exists]
    constructor
    · intro h
      obtain ⟨hx1, hx2, hy1, hy2⟩ := small_box x y s (by omega)
      refine ⟨(x + 6).toNat, (y + 6).toNat, s, ⟨⟨by omega, by omega⟩, ?_⟩, ?_⟩
      · have e := F_FN (x + 6).toNat (y + 6).toNat s
        rw [show (((x + 6).toNat : ℕ) : ℤ) - 6 = x by omega,
          show (((y + 6).toNat : ℕ) : ℤ) - 6 = y by omega, h] at e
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
  rw [sumR_eq, ← Fin.sum_univ_eq_sum_range (fun s => cond (Nat.beq (FN a b s) f) 1 0) 18]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  dsimp only
  cases h : Nat.beq (FN a b s.val) f
  · rw [if_neg (Nat.ne_of_beq_eq_false h)]
    rfl
  · rw [if_pos (Nat.eq_of_beq_eq_true h)]
    rfl

theorem a_eq_cnt (n : ℕ) : OMA.S_oeis_a314259.a n = cnt n := by
  rw [OMA.S_oeis_a314259.a, cnt]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, dist_eq]
  have := F_nonneg v
  omega

theorem a_eq_S (n : ℕ) (hn : 18 ≤ n) : (OMA.S_oeis_a314259.a n : ℤ) = S n := by
  rw [a_eq_cnt]
  exact cnt_eq_S n (by exact_mod_cast hn)

theorem a_eq_b (n : ℕ) : OMA.S_oeis_a314259.a n = b n := by
  rcases (show n < 18 ∨ 18 ≤ n by omega) with h | h
  · rw [a_eq_cnt, cnt_small _ (by omega)]
    exact small_eq n (by omega) h
  · have h1 := a_eq_S n h
    rw [S_eq_b n h] at h1
    exact_mod_cast h1

def drec_baseK : PLift (∀ t : ℕ, t < 24 → dv (t + 14) + 2 * dv (t + 12) + 2 * dv (t + 10) + 3 * dv (t + 8) + 3 * dv (t + 6) + 2 * dv (t + 4) + 2 * dv (t + 2) + dv (t + 0) = 2 * dv (t + 13) + 2 * dv (t + 11) + 2 * dv (t + 9) + 4 * dv (t + 7) + 2 * dv (t + 5) + 2 * dv (t + 3) + 2 * dv (t + 1)) :=
  ⟨by decide +kernel⟩

theorem drec_base : ∀ t : ℕ, t < 24 → dv (t + 14) + 2 * dv (t + 12) + 2 * dv (t + 10) + 3 * dv (t + 8) + 3 * dv (t + 6) + 2 * dv (t + 4) + 2 * dv (t + 2) + dv (t + 0) = 2 * dv (t + 13) + 2 * dv (t + 11) + 2 * dv (t + 9) + 4 * dv (t + 7) + 2 * dv (t + 5) + 2 * dv (t + 3) + 2 * dv (t + 1) := drec_baseK.down

theorem drec (t : ℕ) : (dv (t + 14) : ℤ) = 2 * (dv (t + 13) : ℤ) - 2 * (dv (t + 12) : ℤ) + 2 * (dv (t + 11) : ℤ) - 2 * (dv (t + 10) : ℤ) + 2 * (dv (t + 9) : ℤ) - 3 * (dv (t + 8) : ℤ) + 4 * (dv (t + 7) : ℤ) - 3 * (dv (t + 6) : ℤ) + 2 * (dv (t + 5) : ℤ) - 2 * (dv (t + 4) : ℤ) + 2 * (dv (t + 3) : ℤ) - 2 * (dv (t + 2) : ℤ) + 2 * (dv (t + 1) : ℤ) - (dv (t + 0) : ℤ) := by
  have e : ∀ o : ℕ, dv (t + o) = dv (t % 24 + o) := fun o => by
    rw [dv, dv, Nat.mod_add_mod]
  rw [e 0, e 1, e 2, e 3, e 4, e 5, e 6, e 7, e 8, e 9, e 10, e 11, e 12, e 13, e 14]
  have h := congrArg (Nat.cast : ℕ → ℤ) (drec_base (t % 24) (Nat.mod_lt _ (by norm_num)))
  push_cast at h
  linarith

def recur_baseK : PLift (∀ q : ℕ, q < 24 → b (q + 15) + 2 * b (q + 13) + 2 * b (q + 11) + 3 * b (q + 9) + 3 * b (q + 7) + 2 * b (q + 5) + 2 * b (q + 3) + b (q + 1) = 2 * b (q + 14) + 2 * b (q + 12) + 2 * b (q + 10) + 4 * b (q + 8) + 2 * b (q + 6) + 2 * b (q + 4) + 2 * b (q + 2)) :=
  ⟨by decide +kernel⟩

theorem recur_base : ∀ q : ℕ, q < 24 → b (q + 15) + 2 * b (q + 13) + 2 * b (q + 11) + 3 * b (q + 9) + 3 * b (q + 7) + 2 * b (q + 5) + 2 * b (q + 3) + b (q + 1) = 2 * b (q + 14) + 2 * b (q + 12) + 2 * b (q + 10) + 4 * b (q + 8) + 2 * b (q + 6) + 2 * b (q + 4) + 2 * b (q + 2) := recur_baseK.down

theorem b_recur (q : ℕ) : (b (q + 15) : ℤ) = 2 * b (q + 14) - 2 * b (q + 13) + 2 * b (q + 12) - 2 * b (q + 11) + 2 * b (q + 10) - 3 * b (q + 9) + 4 * b (q + 8) - 3 * b (q + 7) + 2 * b (q + 6) - 2 * b (q + 5) + 2 * b (q + 4) - 2 * b (q + 3) + 2 * b (q + 2) - b (q + 1) := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rcases (show q < 24 ∨ 24 ≤ q by omega) with hq | hq
    · have h := congrArg (Nat.cast : ℕ → ℤ) (recur_base q hq)
      push_cast at h
      linarith
    · obtain ⟨v, rfl⟩ : ∃ v, q = v + 24 := ⟨q - 24, by omega⟩
      have h0 : (b (v + 15) : ℤ) = 2 * b (v + 14) - 2 * b (v + 13) + 2 * b (v + 12) - 2 * b (v + 11) + 2 * b (v + 10) - 3 * b (v + 9) + 4 * b (v + 8) - 3 * b (v + 7) + 2 * b (v + 6) - 2 * b (v + 5) + 2 * b (v + 4) - 2 * b (v + 3) + 2 * b (v + 2) - b (v + 1) := ih (v + 0) (by omega)
      have hd := drec v
      have s1 : (b (v + 25) : ℤ) = b (v + 1) + dv (v + 0) := by
        have h := b_step (v + 1) (by omega)
        rw [show v + 1 + 24 = v + 25 by omega, show v + 1 - 1 = v + 0 by omega] at h
        exact_mod_cast h
      have s2 : (b (v + 26) : ℤ) = b (v + 2) + dv (v + 1) := by
        have h := b_step (v + 2) (by omega)
        rw [show v + 2 + 24 = v + 26 by omega, show v + 2 - 1 = v + 1 by omega] at h
        exact_mod_cast h
      have s3 : (b (v + 27) : ℤ) = b (v + 3) + dv (v + 2) := by
        have h := b_step (v + 3) (by omega)
        rw [show v + 3 + 24 = v + 27 by omega, show v + 3 - 1 = v + 2 by omega] at h
        exact_mod_cast h
      have s4 : (b (v + 28) : ℤ) = b (v + 4) + dv (v + 3) := by
        have h := b_step (v + 4) (by omega)
        rw [show v + 4 + 24 = v + 28 by omega, show v + 4 - 1 = v + 3 by omega] at h
        exact_mod_cast h
      have s5 : (b (v + 29) : ℤ) = b (v + 5) + dv (v + 4) := by
        have h := b_step (v + 5) (by omega)
        rw [show v + 5 + 24 = v + 29 by omega, show v + 5 - 1 = v + 4 by omega] at h
        exact_mod_cast h
      have s6 : (b (v + 30) : ℤ) = b (v + 6) + dv (v + 5) := by
        have h := b_step (v + 6) (by omega)
        rw [show v + 6 + 24 = v + 30 by omega, show v + 6 - 1 = v + 5 by omega] at h
        exact_mod_cast h
      have s7 : (b (v + 31) : ℤ) = b (v + 7) + dv (v + 6) := by
        have h := b_step (v + 7) (by omega)
        rw [show v + 7 + 24 = v + 31 by omega, show v + 7 - 1 = v + 6 by omega] at h
        exact_mod_cast h
      have s8 : (b (v + 32) : ℤ) = b (v + 8) + dv (v + 7) := by
        have h := b_step (v + 8) (by omega)
        rw [show v + 8 + 24 = v + 32 by omega, show v + 8 - 1 = v + 7 by omega] at h
        exact_mod_cast h
      have s9 : (b (v + 33) : ℤ) = b (v + 9) + dv (v + 8) := by
        have h := b_step (v + 9) (by omega)
        rw [show v + 9 + 24 = v + 33 by omega, show v + 9 - 1 = v + 8 by omega] at h
        exact_mod_cast h
      have s10 : (b (v + 34) : ℤ) = b (v + 10) + dv (v + 9) := by
        have h := b_step (v + 10) (by omega)
        rw [show v + 10 + 24 = v + 34 by omega, show v + 10 - 1 = v + 9 by omega] at h
        exact_mod_cast h
      have s11 : (b (v + 35) : ℤ) = b (v + 11) + dv (v + 10) := by
        have h := b_step (v + 11) (by omega)
        rw [show v + 11 + 24 = v + 35 by omega, show v + 11 - 1 = v + 10 by omega] at h
        exact_mod_cast h
      have s12 : (b (v + 36) : ℤ) = b (v + 12) + dv (v + 11) := by
        have h := b_step (v + 12) (by omega)
        rw [show v + 12 + 24 = v + 36 by omega, show v + 12 - 1 = v + 11 by omega] at h
        exact_mod_cast h
      have s13 : (b (v + 37) : ℤ) = b (v + 13) + dv (v + 12) := by
        have h := b_step (v + 13) (by omega)
        rw [show v + 13 + 24 = v + 37 by omega, show v + 13 - 1 = v + 12 by omega] at h
        exact_mod_cast h
      have s14 : (b (v + 38) : ℤ) = b (v + 14) + dv (v + 13) := by
        have h := b_step (v + 14) (by omega)
        rw [show v + 14 + 24 = v + 38 by omega, show v + 14 - 1 = v + 13 by omega] at h
        exact_mod_cast h
      have s15 : (b (v + 39) : ℤ) = b (v + 15) + dv (v + 14) := by
        have h := b_step (v + 15) (by omega)
        rw [show v + 15 + 24 = v + 39 by omega, show v + 15 - 1 = v + 14 by omega] at h
        exact_mod_cast h
      show (b (v + 39) : ℤ) = 2 * b (v + 38) - 2 * b (v + 37) + 2 * b (v + 36) - 2 * b (v + 35) + 2 * b (v + 34) - 3 * b (v + 33) + 4 * b (v + 32) - 3 * b (v + 31) + 2 * b (v + 30) - 2 * b (v + 29) + 2 * b (v + 28) - 2 * b (v + 27) + 2 * b (v + 26) - b (v + 25)
      linear_combination s15 - (2) * s14 - (-2) * s13 - (2) * s12 - (-2) * s11 - (2) * s10 - (-3) * s9 - (4) * s8 - (-3) * s7 - (2) * s6 - (-2) * s5 - (2) * s4 - (-2) * s3 - (2) * s2 - (-1) * s1 + h0 + hd

theorem recur : ∀ n : ℕ, 14 < n → (OMA.S_oeis_a314259.a n : ℤ) = 2 * OMA.S_oeis_a314259.a (n - 1) - 2 * OMA.S_oeis_a314259.a (n - 2) + 2 * OMA.S_oeis_a314259.a (n - 3) - 2 * OMA.S_oeis_a314259.a (n - 4) + 2 * OMA.S_oeis_a314259.a (n - 5) - 3 * OMA.S_oeis_a314259.a (n - 6) + 4 * OMA.S_oeis_a314259.a (n - 7) - 3 * OMA.S_oeis_a314259.a (n - 8) + 2 * OMA.S_oeis_a314259.a (n - 9) - 2 * OMA.S_oeis_a314259.a (n - 10) + 2 * OMA.S_oeis_a314259.a (n - 11) - 2 * OMA.S_oeis_a314259.a (n - 12) + 2 * OMA.S_oeis_a314259.a (n - 13) - OMA.S_oeis_a314259.a (n - 14) := by
  intro n hn
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 15 := ⟨n - 15, by omega⟩
  rw [show q + 15 - 1 = q + 14 by omega, show q + 15 - 2 = q + 13 by omega, show q + 15 - 3 = q + 12 by omega, show q + 15 - 4 = q + 11 by omega, show q + 15 - 5 = q + 10 by omega, show q + 15 - 6 = q + 9 by omega, show q + 15 - 7 = q + 8 by omega, show q + 15 - 8 = q + 7 by omega, show q + 15 - 9 = q + 6 by omega, show q + 15 - 10 = q + 5 by omega, show q + 15 - 11 = q + 4 by omega, show q + 15 - 12 = q + 3 by omega, show q + 15 - 13 = q + 2 by omega, show q + 15 - 14 = q + 1 by omega]
  simp only [a_eq_b]
  exact b_recur q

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

def gfL (n : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (b n) (Nat.mul 2 (bk n 2))) (Nat.mul 2 (bk n 4))) (Nat.mul 3 (bk n 6))) (Nat.mul 3 (bk n 8))) (Nat.mul 2 (bk n 10))) (Nat.mul 2 (bk n 12))) (bk n 14)

def gfR (n : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 2 (bk n 1)) (Nat.mul 2 (bk n 3))) (Nat.mul 2 (bk n 5))) (Nat.mul 4 (bk n 7))) (Nat.mul 2 (bk n 9))) (Nat.mul 2 (bk n 11))) (Nat.mul 2 (bk n 13))) (ind n 0)) (Nat.mul 3 (ind n 1))) (Nat.mul 3 (ind n 2))) (Nat.mul 4 (ind n 3))) (Nat.mul 6 (ind n 5))) (ind n 6)) (Nat.mul 9 (ind n 7))) (ind n 8)) (Nat.mul 6 (ind n 9))) (Nat.mul 4 (ind n 11))) (Nat.mul 3 (ind n 12))) (Nat.mul 3 (ind n 13))) (ind n 14)

def gfK : PLift ((allR 15 fun n => Nat.beq (gfL n) (gfR n)) = true) :=
  ⟨by decide +kernel⟩

theorem gf_low (n : ℕ) (hn : n < 15) :
    1 * (b (n) : ℚ) - 2 * (if 1 ≤ n then (b (n - 1) : ℚ) else 0) + 2 * (if 2 ≤ n then (b (n - 2) : ℚ) else 0) - 2 * (if 3 ≤ n then (b (n - 3) : ℚ) else 0) + 2 * (if 4 ≤ n then (b (n - 4) : ℚ) else 0) - 2 * (if 5 ≤ n then (b (n - 5) : ℚ) else 0) + 3 * (if 6 ≤ n then (b (n - 6) : ℚ) else 0) - 4 * (if 7 ≤ n then (b (n - 7) : ℚ) else 0) + 3 * (if 8 ≤ n then (b (n - 8) : ℚ) else 0) - 2 * (if 9 ≤ n then (b (n - 9) : ℚ) else 0) + 2 * (if 10 ≤ n then (b (n - 10) : ℚ) else 0) - 2 * (if 11 ≤ n then (b (n - 11) : ℚ) else 0) + 2 * (if 12 ≤ n then (b (n - 12) : ℚ) else 0) - 2 * (if 13 ≤ n then (b (n - 13) : ℚ) else 0) + 1 * (if 14 ≤ n then (b (n - 14) : ℚ) else 0) =
      (if n = 0 then (1 : ℚ) else 0) * 1 + (if n = 1 then (1 : ℚ) else 0) * 3 + (if n = 2 then (1 : ℚ) else 0) * 3 + (if n = 3 then (1 : ℚ) else 0) * 4 + (if n = 5 then (1 : ℚ) else 0) * 6 + (if n = 6 then (1 : ℚ) else 0) * 1 + (if n = 7 then (1 : ℚ) else 0) * 9 + (if n = 8 then (1 : ℚ) else 0) * 1 + (if n = 9 then (1 : ℚ) else 0) * 6 + (if n = 11 then (1 : ℚ) else 0) * 4 + (if n = 12 then (1 : ℚ) else 0) * 3 + (if n = 13 then (1 : ℚ) else 0) * 3 + (if n = 14 then (1 : ℚ) else 0) * 1 := by
  have h := (allR_iff _ _).1 gfK.down n hn
  rw [Nat.beq_eq] at h
  have hq := congrArg (Nat.cast : ℕ → ℚ) h
  simp only [gfL, gfR, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    Nat.cast_zero, cast_bk, cast_ind] at hq
  linarith

theorem gf_high (q : ℕ) :
    1 * (b (q + 15) : ℚ) - 2 * (if 1 ≤ q + 15 then (b (q + 15 - 1) : ℚ) else 0) + 2 * (if 2 ≤ q + 15 then (b (q + 15 - 2) : ℚ) else 0) - 2 * (if 3 ≤ q + 15 then (b (q + 15 - 3) : ℚ) else 0) + 2 * (if 4 ≤ q + 15 then (b (q + 15 - 4) : ℚ) else 0) - 2 * (if 5 ≤ q + 15 then (b (q + 15 - 5) : ℚ) else 0) + 3 * (if 6 ≤ q + 15 then (b (q + 15 - 6) : ℚ) else 0) - 4 * (if 7 ≤ q + 15 then (b (q + 15 - 7) : ℚ) else 0) + 3 * (if 8 ≤ q + 15 then (b (q + 15 - 8) : ℚ) else 0) - 2 * (if 9 ≤ q + 15 then (b (q + 15 - 9) : ℚ) else 0) + 2 * (if 10 ≤ q + 15 then (b (q + 15 - 10) : ℚ) else 0) - 2 * (if 11 ≤ q + 15 then (b (q + 15 - 11) : ℚ) else 0) + 2 * (if 12 ≤ q + 15 then (b (q + 15 - 12) : ℚ) else 0) - 2 * (if 13 ≤ q + 15 then (b (q + 15 - 13) : ℚ) else 0) + 1 * (if 14 ≤ q + 15 then (b (q + 15 - 14) : ℚ) else 0) =
      (if q + 15 = 0 then (1 : ℚ) else 0) * 1 + (if q + 15 = 1 then (1 : ℚ) else 0) * 3 + (if q + 15 = 2 then (1 : ℚ) else 0) * 3 + (if q + 15 = 3 then (1 : ℚ) else 0) * 4 + (if q + 15 = 5 then (1 : ℚ) else 0) * 6 + (if q + 15 = 6 then (1 : ℚ) else 0) * 1 + (if q + 15 = 7 then (1 : ℚ) else 0) * 9 + (if q + 15 = 8 then (1 : ℚ) else 0) * 1 + (if q + 15 = 9 then (1 : ℚ) else 0) * 6 + (if q + 15 = 11 then (1 : ℚ) else 0) * 4 + (if q + 15 = 12 then (1 : ℚ) else 0) * 3 + (if q + 15 = 13 then (1 : ℚ) else 0) * 3 + (if q + 15 = 14 then (1 : ℚ) else 0) * 1 := by
  have h : (b (q + 15) : ℤ) = 2 * b (q + 14) - 2 * b (q + 13) + 2 * b (q + 12) - 2 * b (q + 11) + 2 * b (q + 10) - 3 * b (q + 9) + 4 * b (q + 8) - 3 * b (q + 7) + 2 * b (q + 6) - 2 * b (q + 5) + 2 * b (q + 4) - 2 * b (q + 3) + 2 * b (q + 2) - b (q + 1) := b_recur (q + 0)
  have hq := congrArg (fun z : ℤ => (z : ℚ)) h
  push_cast at hq
  simp only [show q + 15 - 1 = q + 14 by omega, show 1 ≤ q + 15 by omega, show q + 15 - 2 = q + 13 by omega, show 2 ≤ q + 15 by omega, show q + 15 - 3 = q + 12 by omega, show 3 ≤ q + 15 by omega, show q + 15 - 4 = q + 11 by omega, show 4 ≤ q + 15 by omega, show q + 15 - 5 = q + 10 by omega, show 5 ≤ q + 15 by omega, show q + 15 - 6 = q + 9 by omega, show 6 ≤ q + 15 by omega, show q + 15 - 7 = q + 8 by omega, show 7 ≤ q + 15 by omega, show q + 15 - 8 = q + 7 by omega, show 8 ≤ q + 15 by omega, show q + 15 - 9 = q + 6 by omega, show 9 ≤ q + 15 by omega, show q + 15 - 10 = q + 5 by omega, show 10 ≤ q + 15 by omega, show q + 15 - 11 = q + 4 by omega, show 11 ≤ q + 15 by omega, show q + 15 - 12 = q + 3 by omega, show 12 ≤ q + 15 by omega, show q + 15 - 13 = q + 2 by omega, show 13 ≤ q + 15 by omega, show q + 15 - 14 = q + 1 by omega, show 14 ≤ q + 15 by omega, show ¬ q + 15 = 0 by omega, show ¬ q + 15 = 1 by omega, show ¬ q + 15 = 2 by omega, show ¬ q + 15 = 3 by omega, show ¬ q + 15 = 5 by omega, show ¬ q + 15 = 6 by omega, show ¬ q + 15 = 7 by omega, show ¬ q + 15 = 8 by omega, show ¬ q + 15 = 9 by omega, show ¬ q + 15 = 11 by omega, show ¬ q + 15 = 12 by omega, show ¬ q + 15 = 13 by omega, show ¬ q + 15 = 14 by omega, if_true, if_false]
  linear_combination (1) * hq

open PowerSeries in
theorem gf_den (A : ℚ⟦X⟧) : A * ((X - 1) ^ 2 * (X ^ 2 + 1) ^ 2 * (X ^ 4 + 1) * (X ^ 4 - X ^ 2 + 1)) = C 1 * A - C 2 * (A * X ^ 1) + C 2 * (A * X ^ 2) - C 2 * (A * X ^ 3) + C 2 * (A * X ^ 4) - C 2 * (A * X ^ 5) + C 3 * (A * X ^ 6) - C 4 * (A * X ^ 7) + C 3 * (A * X ^ 8) - C 2 * (A * X ^ 9) + C 2 * (A * X ^ 10) - C 2 * (A * X ^ 11) + C 2 * (A * X ^ 12) - C 2 * (A * X ^ 13) + C 1 * (A * X ^ 14) := by
  simp only [map_ofNat, map_one]
  ring

open PowerSeries in
theorem gf_num : ((X ^ 2 + X + 1) * (X ^ 12 + 2 * X ^ 11 + 2 * X ^ 9 - 2 * X ^ 8 + 6 * X ^ 7 - 3 * X ^ 6 + 6 * X ^ 5 - 2 * X ^ 4 + 2 * X ^ 3 + 2 * X + 1) : ℚ⟦X⟧) = X ^ 0 * C 1 + X ^ 1 * C 3 + X ^ 2 * C 3 + X ^ 3 * C 4 + X ^ 5 * C 6 + X ^ 6 * C 1 + X ^ 7 * C 9 + X ^ 8 * C 1 + X ^ 9 * C 6 + X ^ 11 * C 4 + X ^ 12 * C 3 + X ^ 13 * C 3 + X ^ 14 * C 1 := by
  simp only [map_ofNat, map_one]
  ring

open PowerSeries in
theorem gf : PowerSeries.mk (fun n => (OMA.S_oeis_a314259.a n : ℚ)) * ((X - 1) ^ 2 * (X ^ 2 + 1) ^ 2 * (X ^ 4 + 1) * (X ^ 4 - X ^ 2 + 1)) =
      (X ^ 2 + X + 1) * (X ^ 12 + 2 * X ^ 11 + 2 * X ^ 9 - 2 * X ^ 8 + 6 * X ^ 7 - 3 * X ^ 6 + 6 * X ^ 5 - 2 * X ^ 4 + 2 * X ^ 3 + 2 * X + 1) := by
  set A : ℚ⟦X⟧ := PowerSeries.mk (fun n => (OMA.S_oeis_a314259.a n : ℚ)) with hA
  rw [gf_den A, gf_num]
  ext n
  have hc : ∀ k, coeff k A = (b k : ℚ) := fun k => by rw [hA, coeff_mk, a_eq_b]
  simp only [map_add, map_sub, map_neg, coeff_C_mul, coeff_mul_C, coeff_X_pow, coeff_mul_X_pow', hc]
  rcases Nat.lt_or_ge n 15 with hn | hn
  · linarith [gf_low n hn]
  · obtain ⟨q, rfl⟩ : ∃ q, n = q + 15 := ⟨n - 15, by omega⟩
    linarith [gf_high q]

end Count


end OMA.P_oeis_a314259

theorem OMA.solution : type_of% @OMA.S_oeis_a314259.main :=
  ⟨OMA.P_oeis_a314259.Count.gf, OMA.P_oeis_a314259.Count.recur⟩
