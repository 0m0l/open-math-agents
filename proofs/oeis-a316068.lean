import OMAStatements.S_oeis_a316068

namespace OMA.S_oeis_a316068






/-- The vertex of class s in the cell (x, y) of the translation lattice is (x, y, s). -/
abbrev V := ℤ × ℤ × Fin 14

/-- Field k of the B-bit fields packed in the natural number T. -/
def tgetN (T B k : ℕ) : ℕ := T >>> (B * k) % 2 ^ B

/-- Field k of the B-bit fields packed in the natural number T, each stored as value + off. -/
def tget (T B off k : ℕ) : ℤ := (tgetN T B k : ℤ) - (off : ℤ)

def CcT (s : ℕ) : ℕ :=
  match s with
  | 0 => 659419527305
  | 1 => 810870457430
  | 2 => 806289233255
  | 3 => 664574322005
  | 4 => 737873908805
  | 5 => 517704616055
  | 6 => 586406201480
  | 7 => 737587647830
  | 8 => 591291512405
  | 9 => 517990877030
  | 10 => 659705788280
  | 11 => 733006423655
  | 12 => 664288061030
  | 13 => 590987425655
  | _ => 0

/-- The potential of facet i is Ac i * x + Bc i * y + Cc s i at (x, y, s) (packed tables, which
the kernel reads in constant time). -/
def Ac (i : Fin 10) : ℤ := tget 371694741605 4 8 i.val

def Bc (i : Fin 10) : ℤ := tget 811156718405 4 8 i.val

def Cc (s : Fin 14) (i : Fin 10) : ℤ := tget (CcT s.val) 4 8 i.val

/-- The same tables in natural numbers, for the kernel checks: each value is stored as value + 8. -/
def AcN (i : ℕ) : ℕ := tgetN 371694741605 4 i

def BcN (i : ℕ) : ℕ := tgetN 811156718405 4 i

def CcN (s i : ℕ) : ℕ := tgetN (CcT s) 4 i

theorem Ac_eq (i : Fin 10) : Ac i = (AcN i.val : ℤ) - 8 := rfl

theorem Bc_eq (i : Fin 10) : Bc i = (BcN i.val : ℤ) - 8 := rfl

theorem Cc_eq (s : Fin 14) (i : Fin 10) : Cc s i = (CcN s.val i.val : ℤ) - 8 := rfl


/-- The potential of facet i at v (facets in angular order around the growth polygon). -/
def pot (v : V) (i : Fin 10) : ℤ := Ac i * v.1 + Bc i * v.2.1 + Cc v.2.2 i

/-- The largest facet potential at v. -/
def F (v : V) : ℤ := max (max (max (max (max (max (max (max (max (pot v 0) (pot v 1)) (pot v 2)) (pot v 3)) (pot v 4)) (pot v 5)) (pot v 6)) (pot v 7)) (pot v 8)) (pot v 9)

theorem le_F0 (v : V) : pot v 0 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_refl _)))))))))
theorem le_F1 (v : V) : pot v 1 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))))))
theorem le_F2 (v : V) : pot v 2 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))))))
theorem le_F3 (v : V) : pot v 3 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))))
theorem le_F4 (v : V) : pot v 4 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))))
theorem le_F5 (v : V) : pot v 5 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))
theorem le_F6 (v : V) : pot v 6 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))
theorem le_F7 (v : V) : pot v 7 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
theorem le_F8 (v : V) : pot v 8 ≤ F v := le_max_of_le_left (le_max_right _ _)
theorem le_F9 (v : V) : pot v 9 ≤ F v := le_max_right _ _

theorem le_F (v : V) (i : Fin 10) : pot v i ≤ F v := by
  fin_cases i
  exacts [le_F0 v, le_F1 v, le_F2 v, le_F3 v, le_F4 v, le_F5 v, le_F6 v, le_F7 v, le_F8 v, le_F9 v]

theorem F_le (v : V) (t : ℤ) (h0 : pot v 0 ≤ t) (h1 : pot v 1 ≤ t) (h2 : pot v 2 ≤ t) (h3 : pot v 3 ≤ t) (h4 : pot v 4 ≤ t) (h5 : pot v 5 ≤ t) (h6 : pot v 6 ≤ t) (h7 : pot v 7 ≤ t) (h8 : pot v 8 ≤ t) (h9 : pot v 9 ≤ t) : F v ≤ t :=
  max_le (max_le (max_le (max_le (max_le (max_le (max_le (max_le (max_le (h0) h1) h2) h3) h4) h5) h6) h7) h8) h9

theorem F_le_all (v : V) (t : ℤ) (h : ∀ i, pot v i ≤ t) : F v ≤ t :=
  F_le v t (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7) (h 8) (h 9)

theorem max_ex {v : V} {a b : ℤ} (ha : ∃ i, a = pot v i) (hb : ∃ i, b = pot v i) :
    ∃ i, max a b = pot v i := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem exists_F (v : V) : ∃ i, F v = pot v i :=
  max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (⟨0, rfl⟩) ⟨1, rfl⟩) ⟨2, rfl⟩) ⟨3, rfl⟩) ⟨4, rfl⟩) ⟨5, rfl⟩) ⟨6, rfl⟩) ⟨7, rfl⟩) ⟨8, rfl⟩) ⟨9, rfl⟩

/-- A statement about every vertex class follows from the statements about each class. -/
theorem cls (P : Fin 14 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11) (h12 : P 12) (h13 : P 13) : ∀ s, P s := by
  intro s
  fin_cases s
  exacts [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]

/-- The change of the potential of facet j along the edge e. -/
def dl (e : Fin 14 × Fin 14 × ℤ × ℤ) (j : Fin 10) : ℤ := Ac j * e.2.2.1 + Bc j * e.2.2.2 + Cc e.2.1 j - Cc e.1 j

theorem E_step : ∀ e ∈ E, ∀ j : Fin 10, dl e j ≤ 1 ∧ -dl e j ≤ 1 := by
  decide +kernel

theorem E_move : ∀ e ∈ E, e.2.2.1 ≠ 0 ∨ e.2.2.2 ≠ 0 ∨ e.1 ≠ e.2.1 := by
  decide +kernel

theorem adj_of_mem (e : Fin 14 × Fin 14 × ℤ × ℤ) (he : e ∈ E) (x y : ℤ) :
    G.Adj (x, y, e.1) (x + e.2.2.1, y + e.2.2.2, e.2.1) := by
  rw [G, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl ⟨e, he, rfl, rfl, rfl, rfl⟩⟩
  intro h
  simp only [Prod.mk.injEq] at h
  rcases E_move e he with h' | h' | h' <;> omega

/-- Along an edge e the potential of facet j changes by dl e j. -/
theorem shift (x y : ℤ) (e : Fin 14 × Fin 14 × ℤ × ℤ) (j : Fin 10) :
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
theorem farkas (x y : ℤ) (s : Fin 14) (a1 b1 a2 b2 a3 b3 i0 : Fin 10) (t1 t2 t3 r l1 l2 l3 l0 : ℤ)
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
adjacent to i, the fields k1, k2, m1, m2, m0, mj of entry i * 10 + j give the facts pot k1 ≤ pot i,
pot k2 ≤ pot i, 21 ≤ pot i and pot i ≤ pot j + 1 with multipliers m1, m2, m0, mj. -/
def fdN (i j f : ℕ) : ℕ := tgetN 201130624078141792740594249960070880410238898945619141345932119982855848138819464572399615666178246963283409997853566435555155424337610532025698616639629575297431702633979672361130840838210038395024289106413035203309734188075734714170630221095879687543758764152511271875951733786183578364072278504856855225163871596090297794161483523572120483654928903813587811677627612763644714563049840065996153491948481963562145272758718822213970221127823108661792227004656505755468272148902795803681876093593617350166679745763110556806696695250273594671629225536155662903592130059936191508237174517544154312494125416767540289861918755028224846605384025177473430307500353545601894465976631189943744501544075940923394936118596213132929893867841891607201658233760781272794117949747099074672113122763714053535104743645017850596461852150225679283220144304799969971345965620962778881756973490425800163328 5 ((i * 10 + j) * 6 + f)

def fd (i j : Fin 10) (f : ℕ) : ℤ := (fdN i.val j.val f : ℤ)

def fk1 (i j : Fin 10) : Fin 10 := ⟨fdN i.val j.val 0 % 10, Nat.mod_lt _ (by norm_num)⟩

def fk2 (i j : Fin 10) : Fin 10 := ⟨fdN i.val j.val 1 % 10, Nat.mod_lt _ (by norm_num)⟩

def fm1 (i j : Fin 10) : ℤ := fd i j 2

def fm2 (i j : Fin 10) : ℤ := fd i j 3

def fm0 (i j : Fin 10) : ℤ := fd i j 4

def fmj (i j : Fin 10) : ℤ := fd i j 5

/-- The edges of E by position p, in natural numbers: source and target class, dx + 1, dy + 1, and
the potential changes dl + 8 at entry p * 10 + j. -/
def srcv (p : ℕ) : ℕ := tgetN 431013439936158434579525996434840074354085354472786943907325353633852895788616723202048 4 p

def dstv (p : ℕ) : ℕ := tgetN 393560176919814580806021681965569697538752583519277076805949818153109274574708909184593 4 p

def dxv (p : ℕ) : ℕ := tgetN 7433581400213312262214887000640670437561617 2 p

def dyv (p : ℕ) : ℕ := tgetN 7433581732843541047178549694703723001305428 2 p

def dlvN (p j : ℕ) : ℕ := tgetN 555314061399121892992038874894371650637408593356842031477025363112422349192543534483393423343124161623339064845980472909265708800286808772973788588622505842296616224420010410871469872727986641350530957264806219827683021853874711506836868621965095189406472782663819839382634572990108242997287676294346976332451289337894938111555880254741221197819255158431879356135065305108687548450283769999558564703706271023474779460843501861550766319590882378225409494103568339413834577169955655705249442797617827317906565620301746126187601988050181983744067976487304509276253246746253210644885988178519145000121202085212790334416920354292795452873113692285977266387582156704089726740250982969278001353167962843646881584004327209852481822001146079856508462303250452228017613261565095771896217801898077500018677350504079830733795417487316165661626156659987208403531006890320557873560 4 (p * 10 + j)

def dlv (p : ℕ) (j : Fin 10) : ℤ := (dlvN p j.val : ℤ) - 8

theorem dlv_neg (p : ℕ) (j : Fin 10) (h : dlvN p j.val + 1 ≤ 8) : dlv p j ≤ -1 := by
  unfold dlv
  omega

theorem dlv_le (p : ℕ) (j : Fin 10) (c : ℕ) (h : dlvN p j.val + 1 ≤ c + 8) : dlv p j ≤ (c : ℤ) - 1 := by
  unfold dlv
  omega

/-- The next and the previous facet around the growth polygon. -/
def nxt (i : Fin 10) : Fin 10 := ⟨(i.val + 1) % 10, Nat.mod_lt _ (by norm_num)⟩

def prv (i : Fin 10) : Fin 10 := ⟨(i.val + 9) % 10, Nat.mod_lt _ (by norm_num)⟩

/-- The facets i and j are not equal and not adjacent sides of the growth polygon. -/
def nonadj (i j : Fin 10) : Prop := j ≠ i ∧ j ≠ nxt i ∧ j ≠ prv i

instance : DecidableRel nonadj := fun i j => by unfold nonadj; infer_instance

/-- The x and y parts of the far certificate of (i, j) cancel, in natural numbers (Ac = AcN - 8). -/
def farXYN (i j : ℕ) : Bool :=
  (fdN i j 2 * AcN (fdN i j 0 % 10) + fdN i j 3 * AcN (fdN i j 1 % 10) + fdN i j 5 * AcN i + fdN i j 4 * 8 ==
      (fdN i j 2 + fdN i j 3 + fdN i j 4) * AcN i + fdN i j 5 * AcN j) &&
    (fdN i j 2 * BcN (fdN i j 0 % 10) + fdN i j 3 * BcN (fdN i j 1 % 10) + fdN i j 5 * BcN i + fdN i j 4 * 8 ==
      (fdN i j 2 + fdN i j 3 + fdN i j 4) * BcN i + fdN i j 5 * BcN j)

/-- The constants of the far certificate of (i, j) at class s add up to a positive number. -/
def farCN (s i j : ℕ) : Bool :=
  Nat.blt ((fdN i j 2 + fdN i j 3 + fdN i j 4) * CcN s i + fdN i j 5 * (CcN s j + 1))
    (fdN i j 2 * CcN s (fdN i j 0 % 10) + fdN i j 3 * CcN s (fdN i j 1 % 10) + fdN i j 5 * CcN s i +
      fdN i j 4 * 29)

/-- j is i or a neighbor of i around the growth polygon. -/
def nearB (i j : ℕ) : Bool := j == i || j == (i + 1) % 10 || j == (i + 9) % 10

def farOK : Bool := (List.range 10).all fun i => (List.range 10).all fun j => nearB i j || farXYN i j

def farCOK : Bool :=
  (List.range 14).all fun s => (List.range 10).all fun i => (List.range 10).all fun j => nearB i j || farCN s i j

/-- The edge tables agree with E; dl in natural numbers, moved across (Ac = AcN - 8, dx = dxv - 1). -/
def dlOK : Bool :=
  (List.range 72).all fun p =>
    decide ((E.getD p (0, 0, 0, 0)).1.val = srcv p ∧ (E.getD p (0, 0, 0, 0)).2.1.val = dstv p ∧
      (E.getD p (0, 0, 0, 0)).2.2.1 + 1 = (dxv p : ℤ) ∧ (E.getD p (0, 0, 0, 0)).2.2.2 + 1 = (dyv p : ℤ)) &&
    (List.range 10).all fun j =>
      dlvN p j + 1 * AcN j + 8 * dxv p + 1 * BcN j + 8 * dyv p + CcN (srcv p) j ==
        AcN j * dxv p + BcN j * dyv p + 16 + CcN (dstv p) j + 8

/-- The far certificate of (i, j) at class s, in the integers. -/
def farCert (s : Fin 14) (i j : Fin 10) : Prop :=
  0 ≤ fm1 i j ∧ 0 ≤ fm2 i j ∧ 0 ≤ fmj i j ∧ 0 ≤ fm0 i j ∧
    fm1 i j * (Ac (fk1 i j) - Ac i) + fm2 i j * (Ac (fk2 i j) - Ac i) + fmj i j * (Ac i - Ac j) - fm0 i j * Ac i = 0 ∧
    fm1 i j * (Bc (fk1 i j) - Bc i) + fm2 i j * (Bc (fk2 i j) - Bc i) + fmj i j * (Bc i - Bc j) - fm0 i j * Bc i = 0 ∧
    0 < fm1 i j * (Cc s (fk1 i j) - Cc s i - 0) + fm2 i j * (Cc s (fk2 i j) - Cc s i - 0) +
      fmj i j * (Cc s i - Cc s j - 1) + fm0 i j * (21 - Cc s i)

/-- Beyond F = 20, a facet that is not adjacent to a maximal facet i has slack at least 2. -/
theorem far (s : Fin 14) (i j : Fin 10) (hc : farCert s i j) (x y : ℤ)
    (h : F (x, y, s) = pot (x, y, s) i) (hF : 20 < F (x, y, s)) :
    pot (x, y, s) j ≤ pot (x, y, s) i + (-2) := by
  by_contra hc'
  exact farkas x y s (fk1 i j) i (fk2 i j) i i j i 0 0 1 21 (fm1 i j) (fm2 i j) (fmj i j) (fm0 i j) hc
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

/-- Descent rules beyond F = 20, for class s, maximal facet i and the slack classes c1, c2 of the
next and the previous facet: kind 0 names an edge by its position in E; kind 1 is a corner point
within F ≤ 20 (multipliers mu1, mu2, mu0); kinds 2 and 3 are a line of the next or the previous
facet without lattice points (modulus g). -/
def ruleT : ℕ := 650529428813034934534678117034395980496463636548165094066502550945746785444478053904199421188816265538248413825408563415409784955563524394614943379053257433681878124380637501340954069578069867260747232066859185674704906998211228006884075609545320542249700908450808300661988883786584187111487651355988784863522777078378193934927792090065732585497710792549498055897788030506477196438821763675131857687126902968277474139023264918993826321326603089000079609382510895149626173229209720403977325501312165043349948648294708967656787278110705327600634576535036589779121428086728270392031307104177566036984006135412237361198814294156402499295566735756253250267097739082397010531021080700588073435953838642972727102337126204973417720073331001053832214344992099834515889824859502207804462066066065490858282867990757583914764515651579683382291713316486442710483894504536647243606416073085221844725630958589499125109427678804776222260451545338956387297154813096307401552207398193281296951871493238513502751944202833715180182493030437949708183993459367138779455376432399546079578977303136623948558405002494154543836707054194185227621296875557846871257786324367195105067126709861318835133705737818318261866194010256587338858853243195192406653397004169625872848083645755296148643643032695971310412423012882673496296221290623798096561939705373637901109663252449362127961017284982211536546882110157279486112658103410858340008017851561309754922700406369494424789828512905428563917775597876037107700288572405806035522253222261016997428072449790951853060703203248439168738464082705443759515063182776518763480942084879342868220481203552333086656612341208708285783559707977582209291752442733695119199555507369853678066944445437955077197843107876705947231786131810404242973105073071361076425535758933753688169158521491806862817046910430365867134503992989351464348563774435547878041104626727398680371073841501993859115431175444895842622091779033780177199876926413579857664828274205405209146114769822049187344987669422997338654010364921094069128413103856161038371329756367363047598420162105676768955112175694845798430659344206701738662453785110760274303574591603490993590931121913383686107903809454748338980552464843429111689822310736663426241142485017885911702087786158418984630080200498917628792000366106898156478742294697477393800550540656515361720209005445244076525880459418821027837818681997099783032900932569561006841669389610052739771629929346785029853944236933472341103725710947216759436076520408912479949842700262051571313932827696446160679422973293392706878686633776816203928519757720372543025974042658324007914977241743489836714015340986137604706212211600990303649088204
def ruleV : ℕ := 4738839501601953936477925712890661228178989340467128990329427635874873385753768076532062778754593914059341330993518938581868118095356471559481387202232551372437165197712969638942149874092695411818870367570513031846867382974413371236097217580426057178977057906578613758598690479930784292709709050197214625389174391492505736910202943500630452669095158663749271286433529142720403323081736326009652691725381840054775603303145741765965322585438428185482654885609050430892272015279459108119091461045294024243031767967023012140840984141150069725467652913638069675256260054440691112854052905301648022945086060106668023365574286601817661048636386565079915449158311649704574833423463159191308002885695440864030940925652179446220158773884385142954846531104080706523382037867613734710690030915753429593590855108386711264826199534583575840229964479220211962397085618904640364145397722788494851049099902741636514931367295828652974022980914087271510768001453113687095253252199418107556096526451201909354483610808341618418382997741164035894622072163484613440880227311807271705636391397042586247182037729514310631182525964114062014533225575225376503377932157974847409881088
def ruleW (s k : ℕ) : ℕ := ruleV >>> (48 * (ruleT >>> (7 * (s * 90 + k)) % 2 ^ 7)) % 2 ^ 48

def rd (s : Fin 14) (i : Fin 10) (c1 c2 : Fin 3) (f : ℕ) : ℤ :=
  tget (ruleW s.val (((i.val * 3 + c1.val) * 3 + c2.val))) 8 128 f

def rk (s : Fin 14) (i : Fin 10) (c1 c2 : Fin 3) : ℕ := (rd s i c1 c2 0).toNat

def re (s : Fin 14) (i : Fin 10) (c1 c2 : Fin 3) : ℕ := (rd s i c1 c2 1).toNat

def r1 (s : Fin 14) (i : Fin 10) (c1 c2 : Fin 3) : ℤ := rd s i c1 c2 2

def r2 (s : Fin 14) (i : Fin 10) (c1 c2 : Fin 3) : ℤ := rd s i c1 c2 3

def r0 (s : Fin 14) (i : Fin 10) (c1 c2 : Fin 3) : ℤ := rd s i c1 c2 4

def rg (s : Fin 14) (i : Fin 10) (c1 c2 : Fin 3) : ℤ := rd s i c1 c2 5

def ruleOK (s : Fin 14) (i : Fin 10) (c1 c2 : Fin 3) : Bool :=
  if rk s i c1 c2 = 0 then
    decide (re s i c1 c2 < 72 ∧ srcv (re s i c1 c2) = s.val ∧ dlvN (re s i c1 c2) i.val + 1 ≤ 8 ∧
      dlvN (re s i c1 c2) (nxt i).val + 1 ≤ c1.val + 8 ∧ dlvN (re s i c1 c2) (prv i).val + 1 ≤ c2.val + 8)
  else if rk s i c1 c2 = 1 then
    decide (c1.val ≤ 1 ∧ c2.val ≤ 1 ∧ 0 < r0 s i c1 c2 ∧
      r1 s i c1 c2 * (Ac i - Ac (nxt i)) + r2 s i c1 c2 * (Ac i - Ac (prv i)) = r0 s i c1 c2 * Ac i ∧
      r1 s i c1 c2 * (Bc i - Bc (nxt i)) + r2 s i c1 c2 * (Bc i - Bc (prv i)) = r0 s i c1 c2 * Bc i ∧
      r1 s i c1 c2 * ((c1.val : ℤ) - (Cc s i - Cc s (nxt i))) +
        r2 s i c1 c2 * ((c2.val : ℤ) - (Cc s i - Cc s (prv i))) + r0 s i c1 c2 * Cc s i ≤ r0 s i c1 c2 * 20)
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
theorem far_cert (s : Fin 14) (i j : Fin 10) (hij : nonadj i j) : farCert s i j := by
  have hn : nearB i.val j.val = false := by
    obtain ⟨h1, h2, h3⟩ := hij
    have e1 : j.val ≠ i.val := fun h => h1 (Fin.ext h)
    have e2 : j.val ≠ (i.val + 1) % 10 := fun h => h2 (Fin.ext h)
    have e3 : j.val ≠ (i.val + 9) % 10 := fun h => h3 (Fin.ext h)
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

theorem edge_at (p : ℕ) (hp : p < 72) :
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

theorem edge_tab (p : ℕ) (hp : p < 72) :
    (E.getD p (0, 0, 0, 0)).1.val = srcv p ∧ (E.getD p (0, 0, 0, 0)).2.1.val = dstv p ∧
      (E.getD p (0, 0, 0, 0)).2.2.1 + 1 = (dxv p : ℤ) ∧ (E.getD p (0, 0, 0, 0)).2.2.2 + 1 = (dyv p : ℤ) := by
  have h := tables_ok.2.2.1
  unfold dlOK at h
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact (h p hp).1

theorem point_contra (x y : ℤ) (s : Fin 14) (i : Fin 10) (c1 c2 : ℤ) (u1 u2 u0 : ℤ) (hu0 : 0 < u0)
    (ha : u1 * (Ac i - Ac (nxt i)) + u2 * (Ac i - Ac (prv i)) = u0 * Ac i)
    (hb : u1 * (Bc i - Bc (nxt i)) + u2 * (Bc i - Bc (prv i)) = u0 * Bc i)
    (hc : u1 * (c1 - (Cc s i - Cc s (nxt i))) + u2 * (c2 - (Cc s i - Cc s (prv i))) + u0 * Cc s i ≤ u0 * 20)
    (e1 : pot (x, y, s) i - pot (x, y, s) (nxt i) = c1) (e2 : pot (x, y, s) i - pot (x, y, s) (prv i) = c2)
    (hF : 20 < pot (x, y, s) i) : False := by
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

/-- Beyond F = 20 every vertex has a neighbor where F is one less. -/
theorem far_step (s : Fin 14) (i : Fin 10) (x y : ℤ) (h : F (x, y, s) = pot (x, y, s) i)
    (hF : 20 < F (x, y, s)) : ∃ w, G.Adj (x, y, s) w ∧ F w + 1 = F (x, y, s) := by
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
  · -- a corner point within F ≤ 20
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

theorem far_desc (v : V) (hF : 20 < F v) : ∃ w, G.Adj v w ∧ F w + 1 = F v := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨i, hi⟩ := exists_F (x, y, s)
  exact far_step s i x y hi hF

/-- Three bounds pot a_k ≤ t and one linear fact px x + py y + q ≤ 0 at (x, y, s), with
multipliers whose x and y parts cancel and whose constants add up to a positive number, cannot
hold together. -/
theorem farkas_ub (x y : ℤ) (s : Fin 14) (a1 a2 a3 : Fin 10) (t l1 l2 l3 px py q lq : ℤ)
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

theorem box_c0 : ∀ s : Fin 14, 0 < 3 * (Cc s 0 - 20) + 3 * (Cc s 9 - 20) + 0 * (Cc s 0 - 20) + 18 * 8 := by
  decide +kernel

theorem box_c1 : ∀ s : Fin 14, 0 < 3 * (Cc s 4 - 20) + 3 * (Cc s 5 - 20) + 0 * (Cc s 0 - 20) + 18 * 8 := by
  decide +kernel

theorem box_c2 : ∀ s : Fin 14, 0 < 1 * (Cc s 2 - 20) + 0 * (Cc s 0 - 20) + 0 * (Cc s 0 - 20) + 5 * 5 := by
  decide +kernel

theorem box_c3 : ∀ s : Fin 14, 0 < 1 * (Cc s 7 - 20) + 0 * (Cc s 0 - 20) + 0 * (Cc s 0 - 20) + 5 * 5 := by
  decide +kernel

theorem box_c4 : ∀ s : Fin 14, 0 < 3 * (Cc s 4 - (-1)) + 3 * (Cc s 9 - (-1)) + 0 * (Cc s 0 - (-1)) + 0 * 0 := by
  decide +kernel

/-- Every vertex with F at most 20 lies in the cells |x| ≤ 7, |y| ≤ 4 (one certificate per
direction for all classes). -/
theorem near_box (x y : ℤ) (s : Fin 14) (hF : F (x, y, s) ≤ 20) :
    -7 ≤ x ∧ x ≤ 7 ∧ -4 ≤ y ∧ y ≤ 4 := by
  have u := fun k => (le_F (x, y, s) k).trans hF
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hc
  · exact farkas_ub x y s 0 9 0 20 3 3 0 1 0 8 18 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, box_c0 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 4 5 0 20 3 3 0 (-1) 0 8 18 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, box_c1 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 2 0 0 20 1 0 0 0 1 5 5 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, box_c2 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 7 0 0 20 1 0 0 0 (-1) 5 5 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, box_c3 s⟩ (u _) (u _) (u _) (by omega)

theorem F_nonneg (v : V) : 0 ≤ F v := by
  obtain ⟨x, y, s⟩ := v
  by_contra hc
  have u := fun k => (le_F (x, y, s) k).trans (show F (x, y, s) ≤ -1 by omega)
  exact farkas_ub x y s 4 9 0 (-1) 3 3 0 0 0 0 0 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, box_c4 s⟩ (u _) (u _) (u _) (by norm_num)

/-- For the cell (a - 7, b - 4) and class s of the box, the position in E of an edge along which
F descends (0 where none is needed). -/
def hint (a b s : ℕ) : ℕ := 13247830385473729569347984955493453325926978454121634182289478533653622641072434198090119683438212801773740855005764954162831369014772349542899164418448284088090246620573003922171879003974513664534674278911029180936814312065069763532967200700292895482770233977621721049532599621636810972597419079660683804847789698592085843382342969991734233354688767348468593302781623236232861533152098430829456022517327439217517254208380840854235381178390940871783571225280886832780122719736570717877817280290079231823377373459661629756732095030729859054883525486322578938631893324230267678103918516420300495230032505661206768489419261805176310109746924939378628734958859718690250613265821339427789597171081932139014223110048128608227079310938305737079458533721713648472379727959391529683814161474583407355915811030711568090927675905284173116860431087469834113210987529353120908521561908497844963126732493285529408186816380089731242338859863273174561415518688842032731528293661616682101495211184179376588697408191538172734496165300489403580982310112015647091559036834382284141082275746877044334582887014228825467934375589344738480450245502034197374629395555092376877636407015838525134946023730839036801147762732658722136102243640980257907924462248050480430798453359283206109318888128039081120404949694908090079529005250420177628579572792344273426201384208435838609004828320981735460820748088251908897373910459798041479210029009810263018691548395586178956904198187585170697952147251852355667451057681129470872357235340163508281683907938813436425309888506208145470978309541770158044491679419468507766742030208016081025098013121451373899686549399418376567080098349741922468937888692114628210516076276633530276397399577436543774092885369742262711648993952382676518704523779175629937680616285270589258011481621516133463074325477567923663615777305610589342163058890806880773560602910797025827852981802139965458830698947337729711604493716230375720249157575832586119291603275644940412083960242025692240589282055555029270911252550470528260469266598805358764550059289560161116458775515640449642288049131578790268239368112405219213576374654640769140687460754297690586278403578102063488021703400838821656073248210971691150657051297952129716344212416593005494435633147954340285426269483908086735119796176916757364757883730832366938432984816994037545561675421049371707464292934106220342512955572947208775869380311828020172703154871954413111025443583330589987423045839956440143113058002388326442500365555848435145602095665171074442695172764409982112613717477443220645256685641319756912973708983287521942221922338791220682857374187272871089514792119742106514697048108139897793336955632201176627740947158951006954860472220815783320649327652358956146832856445464811694713781168287057535014457719862749823214393169402490566245848330305978583909365811212381087965747509574932092310647346760008393346454479983604820574845879963983067414974307761052689540810243693900064890952035800809089586408310245409094151760282898020788074284917116101083911007723497202949018799538676805919988875324081346926497550038690139765677542316677721090197791119204482325873907679024257866176352274564602818587793817275996930477831264381608616420170474102250526866519609143893476987168232620399265552234210769967369632806173339689526218866495111026275355983554134875019861136733613044902047019773783286514042871844460047467573788509775535641007261246645383939250625649148222001449219460956684406363120395913505481601666702685009217613575387957383322670180706993079929573732611994629101007561702909851535849080770403729844975849127799486549007776057561254276591949915705001775393834320484166818022709071194490120973007065585434032179472059906604356665725282757334934632747046075481498214695490969634200513080138945866493632132396590434238150705565637679685983035372056306988152259408453609455616 >>> (7 * ((a * 9 + b) * 14 + s)) % 2 ^ 7

/-- The near box in natural numbers: at the cell (a - 7, b - 4) and class s, potential i plus
34 + 3 a + 5 b, with non-negative coefficients. -/
def fnt (a b s : ℕ) (i : Fin 10) : ℕ :=
  tgetN 5190865680 4 i.val * a + tgetN 591254392850 4 i.val * b + tgetN 3453500716438580929260973802993779549991723458951854018870079729970742765752490234127675016921187602214046729776590462824934524077713362540885550531648652943379504629361650617158301798491860701091332612802304346233538286728220530789564656001676363715584347367403836976174324681922502129324236868 7 (s * 10 + i.val)

def FN (a b s : ℕ) : ℕ := max (max (max (max (max (max (max (max (max (fnt a b s 0) (fnt a b s 1)) (fnt a b s 2)) (fnt a b s 3)) (fnt a b s 4)) (fnt a b s 5)) (fnt a b s 6)) (fnt a b s 7)) (fnt a b s 8)) (fnt a b s 9)

theorem fnt_tab : ∀ s : Fin 14, ∀ i : Fin 10, (tgetN 5190865680 4 i.val : ℤ) = Ac i + 3 ∧
    (tgetN 591254392850 4 i.val : ℤ) = Bc i + 5 ∧
    (tgetN 3453500716438580929260973802993779549991723458951854018870079729970742765752490234127675016921187602214046729776590462824934524077713362540885550531648652943379504629361650617158301798491860701091332612802304346233538286728220530789564656001676363715584347367403836976174324681922502129324236868 7 (s.val * 10 + i.val) : ℤ) = Cc s i - Ac i * 7 - Bc i * 4 + 34 := by
  decide +kernel

theorem fnt_eq (a b : ℕ) (s : Fin 14) (i : Fin 10) :
    (fnt a b s.val i : ℤ) = pot ((a : ℤ) - 7, (b : ℤ) - 4, s) i + (34 + 3 * a + 5 * b) := by
  obtain ⟨h1, h2, h3⟩ := fnt_tab s i
  simp only [fnt, pot]
  push_cast
  rw [h1, h2, h3]
  ring

theorem FN_eq (a b : ℕ) (s : Fin 14) :
    (FN a b s.val : ℤ) = F ((a : ℤ) - 7, (b : ℤ) - 4, s) + (34 + 3 * a + 5 * b) := by
  simp only [FN, F, Nat.cast_max, fnt_eq, max_add_add_right]

/-- Every vertex of the box with F at most 20, other than v0, has a neighbor where F is one less:
the edge at position hint (FN of the neighbor + 1 + (3 + 5) 1 = FN + 3 dx' + 5 dy', with
dx' = dx + 1 and dy' = dy + 1). -/
def nearOK : Bool :=
  (List.range 15).all fun a => (List.range 9).all fun b => (List.range 14).all fun s =>
    Nat.blt (54 + 3 * a + 5 * b) (FN a b s) || (a == 7 && b == 4 && s == 6) ||
      (Nat.blt (hint a b s) 72 && srcv (hint a b s) == s && Nat.ble 1 (a + dxv (hint a b s)) &&
        Nat.ble 1 (b + dyv (hint a b s)) &&
        FN (a + dxv (hint a b s) - 1) (b + dyv (hint a b s) - 1) (dstv (hint a b s)) + 1 + 8 ==
          FN a b s + 3 * dxv (hint a b s) + 5 * dyv (hint a b s))

theorem nearOK_eq : nearOK = true := by
  decide +kernel

theorem near_desc (v : V) (hF : F v ≤ 20) (hv : v ≠ v0) : ∃ w, G.Adj v w ∧ F w + 1 = F v := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨hx1, hx2, hy1, hy2⟩ := near_box x y s hF
  have h := nearOK_eq
  unfold nearOK at h
  simp only [List.all_eq_true, List.mem_range] at h
  have h' := h (x + 7).toNat (by omega) (y + 4).toNat (by omega) s.val s.isLt
  have ex : (((x + 7).toNat : ℕ) : ℤ) - 7 = x := by omega
  have ey : (((y + 4).toNat : ℕ) : ℤ) - 4 = y := by omega
  generalize (x + 7).toNat = a at h' ex
  generalize (y + 4).toNat = b at h' ey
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
    have hs0 : s = 6 := Fin.ext (by rw [h3]; rfl)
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
    have cw1 : (((a + dxv (hint a b s.val) - 1 : ℕ) : ℤ)) - 7 = x + dx := by omega
    have cw2 : (((b + dyv (hint a b s.val) - 1 : ℕ) : ℤ)) - 4 = y + dy := by omega
    rw [cw1, cw2] at fw
    have cf := congrArg (Nat.cast : ℕ → ℤ) hfe
    push_cast at cf
    omega

theorem desc (v : V) (hv : v ≠ v0) : ∃ w, G.Adj v w ∧ F w + 1 = F v := by
  by_cases hF : F v ≤ 20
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
from below, and for n ≥ 11 the other facets lie below by Farkas certificates (`certG_ok`,
`certC_ok`). So each piece is an interval of integers (`piece_eq`), the sphere size is a sum of floor
quotients (`cnt_eq_S`), and shifting n by 30 moves every quotient by an integer (`inner_shift`,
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
def AW (i : ℕ) : ℕ := tgetN 371694741605 4 i

def BW (i : ℕ) : ℕ := tgetN 811156718405 4 i

def CW (s i : ℕ) : ℕ := tgetN (CcT s) 4 i

theorem A_W (i : Fin 10) : Ac i = (AW i.val : ℤ) - 8 := rfl

theorem B_W (i : Fin 10) : Bc i = (BW i.val : ℤ) - 8 := rfl

theorem C_W (s : Fin 14) (i : Fin 10) : Cc s i = (CW s.val i.val : ℤ) - 8 := rfl

def gcV (k : ℕ) : ℕ := ctabN 447329619 3 k

def gcN (k : ℕ) : ℤ := (gcV k : ℤ)

def gc (i : Fin 10) : ℤ := gcN i.val

def ApV (k : ℕ) : ℕ := ctabN 27280 2 k

def ApN (k : ℕ) : ℤ := (ApV k : ℤ) - 1

def Ap (i : Fin 10) : ℤ := ApN i.val

def BpV (k : ℕ) : ℕ := ctabN 477204545 3 k

def BpN (k : ℕ) : ℤ := (BpV k : ℤ) - 2

def Bp (i : Fin 10) : ℤ := BpN i.val

def alV (k : ℕ) : ℕ := ctabN 419089 2 k

def alN (k : ℕ) : ℤ := (alV k : ℤ) - 1

def al (i : Fin 10) : ℤ := alN i.val

def beV (k : ℕ) : ℕ := ctabN 694276 2 k

def beN (k : ℕ) : ℤ := (beV k : ℤ) - 1

def be (i : Fin 10) : ℤ := beN i.val

def primK : PLift (∀ i : Fin 10, Ac i = gc i * Ap i ∧ Bc i = gc i * Bp i ∧ 0 < gc i ∧ al i * Ap i + be i * Bp i = 1) :=
  ⟨by decide +kernel⟩

theorem prim : ∀ i : Fin 10, Ac i = gc i * Ap i ∧ Bc i = gc i * Bp i ∧ 0 < gc i ∧ al i * Ap i + be i * Bp i = 1 := primK.down

/-- Potential j changes by Dm i j along the line of facet i, per lattice step. -/
def Dm (i j : Fin 10) : ℤ := Ac j * Bp i - Bc j * Ap i

def ka (i j : Fin 10) : ℤ := Ac j * al i + Bc j * be i

def orientK : PLift (∀ i : Fin 10, 0 < Dm i (i - 1) ∧ Dm i (i + 1) < 0) :=
  ⟨by decide +kernel⟩

theorem orient : ∀ i : Fin 10, 0 < Dm i (i - 1) ∧ Dm i (i + 1) < 0 := orientK.down

/-- The point with parameter u on the line Ap i x + Bp i y = c, in class s. -/
def par (s : Fin 14) (i : Fin 10) (c u : ℤ) : V :=
  (al i * c + Bp i * u, be i * c - Ap i * u, s)

theorem pot_par (s : Fin 14) (i j : Fin 10) (c u : ℤ) :
    pot (par s i c u) j = ka i j * c + Dm i j * u + Cc s j := by
  simp only [pot, par, ka, Dm]
  ring

theorem par_inv (v : V) (i : Fin 10) :
    v = par v.2.2 i (Ap i * v.1 + Bp i * v.2.1) (be i * v.1 - al i * v.2.1) := by
  obtain ⟨x, y, s⟩ := v
  have hb := (prim i).2.2.2
  simp only [par, Prod.mk.injEq, and_true]
  constructor
  · linear_combination (-x) * hb
  · linear_combination (-y) * hb

theorem pot_lev (v : V) (i : Fin 10) : pot v i = gc i * (Ap i * v.1 + Bp i * v.2.1) + Cc v.2.2 i := by
  obtain ⟨h1, h2, -, -⟩ := prim i
  simp only [pot]
  rw [h1, h2]
  ring

theorem par_inj (s : Fin 14) (i : Fin 10) (c : ℤ) : Function.Injective (par s i c) := by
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
theorem F_attained (v : V) : ∃ k : Fin 10, pot v k = F v := by
  by_contra hne
  have h : ∀ k, pot v k ≤ F v - 1 := fun k => by
    have h1 := le_F v k
    have h2 : pot v k ≠ F v := fun e => hne ⟨k, e⟩
    omega
  have := F_le v (F v - 1) (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7) (h 8) (h 9)
  omega

/-- The first facet attaining the maximum. -/
noncomputable def fi (v : V) : Fin 10 := Fin.find (fun k => pot v k = F v) (F_attained v)

theorem fi_spec (v : V) : pot v (fi v) = F v ∧ ∀ j, j < fi v → pot v j < F v :=
  ⟨Fin.find_spec (F_attained v), fun j hj =>
    lt_of_le_of_ne (le_F v j) (Fin.find_min (F_attained v) hj)⟩

theorem fi_iff (v : V) (i : Fin 10) : fi v = i ↔ pot v i = F v ∧ ∀ j, j < i → pot v j < F v := by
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
theorem piece_iff (v : V) (i : Fin 10) (n : ℤ) :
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
def prevF (i : ℕ) : ℕ := Nat.mod (Nat.add i 9) 10

def nextF (i : ℕ) : ℕ := Nat.mod (Nat.add i 1) 10

def ehV (k : ℕ) : ℕ := ctabN 1022 1 k

def ekV (k : ℕ) : ℕ := ctabN 512 1 k

def fin_prevK : PLift (∀ i : Fin 10, (i - 1).val = prevF i.val ∧ (if i - 1 < i then (1 : ℤ) else 0) = (ehV i.val : ℤ)) :=
  ⟨by decide +kernel⟩

theorem fin_prev : ∀ i : Fin 10, (i - 1).val = prevF i.val ∧ (if i - 1 < i then (1 : ℤ) else 0) = (ehV i.val : ℤ) := fin_prevK.down

def fin_nextK : PLift (∀ i : Fin 10, (i + 1).val = nextF i.val ∧ (if i + 1 < i then (1 : ℤ) else 0) = (ekV i.val : ℤ)) :=
  ⟨by decide +kernel⟩

theorem fin_next : ∀ i : Fin 10, (i + 1).val = nextF i.val ∧ (if i + 1 < i then (1 : ℤ) else 0) = (ekV i.val : ℤ) := fin_nextK.down

/-! The Farkas multipliers (cf1, cf2, cf3, cf0) of the facet pair (i, j): cf1 times
(pot_(i-1) ≤ pot_i - [i-1 < i]) plus cf2 times (pot_(i+1) ≤ pot_i - [i+1 < i]) plus cf3 times
(pot_i ≤ pot_j) plus cf0 times (11 ≤ pot_i) is a contradiction, for every class. -/

def cf1V (k : ℕ) : ℕ := ctabN 9818968400585230663622835538479674826591532564695706054887719135658209722262439259169564769219381669670555230454939648 4 k

def cf2V (k : ℕ) : ℕ := ctabN 3159015537088189458206265065738204565107941218198322581854790216406084755003381471156846976532648202208468349352114846764536702650542237989888 5 k

def cf3V (k : ℕ) : ℕ := ctabN 3903428492639017577343417364899089600410778484982305866213825960376921678194111246333271543557904787759603013259441664 4 k

def cf0V (k : ℕ) : ℕ := ctabN 711865915577628492293793325704551050535280490032983009552633805884565583586078127837532660163345646931137078549881088 4 k

def cf1 (i j : Fin 10) : ℤ := (cf1V (j.val + 10 * i.val) : ℤ)

def cf2 (i j : Fin 10) : ℤ := (cf2V (j.val + 10 * i.val) : ℤ)

def cf3 (i j : Fin 10) : ℤ := (cf3V (j.val + 10 * i.val) : ℤ)

def cf0 (i j : Fin 10) : ℤ := (cf0V (j.val + 10 * i.val) : ℤ)

/-- The class-independent part of the certificate of (i, j): nonnegative multipliers whose
combination of the gradients vanishes. -/
def certG (i j : Fin 10) : Prop :=
  let h := i - 1
  let k := i + 1
  0 ≤ cf1 i j ∧ 0 ≤ cf2 i j ∧ 0 ≤ cf3 i j ∧ 0 ≤ cf0 i j ∧
    cf1 i j * (Ac h - Ac i) + cf2 i j * (Ac k - Ac i) + cf3 i j * (Ac i - Ac j) - cf0 i j * Ac i = 0 ∧
    cf1 i j * (Bc h - Bc i) + cf2 i j * (Bc k - Bc i) + cf3 i j * (Bc i - Bc j) - cf0 i j * Bc i = 0

/-- The part of the certificate of (i, j) for class s: the combination of the constants is positive. -/
def certC (s : Fin 14) (i j : Fin 10) : Prop :=
  let h := i - 1
  let k := i + 1
  0 < cf1 i j * (Cc s h - Cc s i + (if h < i then 1 else 0)) +
    cf2 i j * (Cc s k - Cc s i + (if k < i then 1 else 0)) + cf3 i j * (Cc s i - Cc s j) +
    cf0 i j * (11 - Cc s i)

/-- j is i or a neighbour of i around the growth polygon. -/
def nearB (i j : ℕ) : Bool := Nat.beq j i || Nat.beq j (nextF i) || Nat.beq j (prevF i)

/-- certG in natural numbers: Ac = AW - 8, Bc = BW - 8, the negative terms moved across. -/
def certGN (i j : ℕ) : Bool :=
  Nat.beq (Nat.add (Nat.add (Nat.add (Nat.mul (cf1V (Nat.add j (Nat.mul 10 i))) (AW (prevF i))) (Nat.mul (cf2V (Nat.add j (Nat.mul 10 i))) (AW (nextF i)))) (Nat.mul (cf3V (Nat.add j (Nat.mul 10 i))) (AW i))) (Nat.mul (cf0V (Nat.add j (Nat.mul 10 i))) 8))
      (Nat.add (Nat.mul (Nat.add (Nat.add (cf1V (Nat.add j (Nat.mul 10 i))) (cf2V (Nat.add j (Nat.mul 10 i)))) (cf0V (Nat.add j (Nat.mul 10 i)))) (AW i)) (Nat.mul (cf3V (Nat.add j (Nat.mul 10 i))) (AW j))) &&
    Nat.beq (Nat.add (Nat.add (Nat.add (Nat.mul (cf1V (Nat.add j (Nat.mul 10 i))) (BW (prevF i))) (Nat.mul (cf2V (Nat.add j (Nat.mul 10 i))) (BW (nextF i)))) (Nat.mul (cf3V (Nat.add j (Nat.mul 10 i))) (BW i))) (Nat.mul (cf0V (Nat.add j (Nat.mul 10 i))) 8))
      (Nat.add (Nat.mul (Nat.add (Nat.add (cf1V (Nat.add j (Nat.mul 10 i))) (cf2V (Nat.add j (Nat.mul 10 i)))) (cf0V (Nat.add j (Nat.mul 10 i)))) (BW i)) (Nat.mul (cf3V (Nat.add j (Nat.mul 10 i))) (BW j)))

/-- certC in natural numbers: Cc = CW - 8, the negative terms moved across. -/
def certCN (s i j : ℕ) : Bool :=
  Nat.blt (Nat.add (Nat.mul (Nat.add (Nat.add (cf1V (Nat.add j (Nat.mul 10 i))) (cf2V (Nat.add j (Nat.mul 10 i)))) (cf0V (Nat.add j (Nat.mul 10 i)))) (CW s i)) (Nat.mul (cf3V (Nat.add j (Nat.mul 10 i))) (CW s j)))
    (Nat.add (Nat.add (Nat.add (Nat.mul (cf1V (Nat.add j (Nat.mul 10 i))) (Nat.add (CW s (prevF i)) (ehV i))) (Nat.mul (cf2V (Nat.add j (Nat.mul 10 i))) (Nat.add (CW s (nextF i)) (ekV i)))) (Nat.mul (cf3V (Nat.add j (Nat.mul 10 i))) (CW s i))) (Nat.mul (cf0V (Nat.add j (Nat.mul 10 i))) 19))

def certGK : PLift ((allR 10 fun i => allR 10 fun j => nearB i j || certGN i j) = true) :=
  ⟨by decide +kernel⟩

/-- The constant parts of the certificates for class s. -/
noncomputable def certS (s : ℕ) : Bool := allR 10 fun i => allR 10 fun j => nearB i j || certCN s i j

/-! The constant parts, checked by the kernel in pieces of consecutive classes. -/

def certCK0 : PLift (allI 0 14 certS = true) :=
  ⟨by decide +kernel⟩

theorem cert_ok (s : ℕ) (hs : s < 14) : certS s = true := by
  exact allI_get _ _ _ certCK0.down s (by omega) (by omega)

theorem beq_ff (x y : ℕ) (h : x ≠ y) : Nat.beq x y = false := by
  cases hb : Nat.beq x y
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem near_false (i j : Fin 10) (e1 : j ≠ i - 1) (e2 : j ≠ i) (e3 : j ≠ i + 1) :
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
theorem certG_ok (i j : Fin 10) (e1 : j ≠ i - 1) (e2 : j ≠ i) (e3 : j ≠ i + 1) : certG i j := by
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
theorem certC_ok (s : Fin 14) (i j : Fin 10) (e1 : j ≠ i - 1) (e2 : j ≠ i) (e3 : j ≠ i + 1) :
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

theorem farkas4 (v : V) (h i k j : Fin 10) (e1 e2 r l1 l2 l3 l0 : ℤ)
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
def lev (s : Fin 14) (i : Fin 10) (n : ℤ) : ℤ := (n - Cc s i) / gc i

theorem lev_mul (s : Fin 14) (i : Fin 10) (n : ℤ) (hd : (n - Cc s i) % gc i = 0) :
    gc i * lev s i n = n - Cc s i :=
  Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hd)

/-- The bound R in Dm i j * u ≤ R that says pot_j ≤ n - [j < i] on the piece (s, i). -/
def Rb (s : Fin 14) (i j : Fin 10) (n : ℤ) : ℤ :=
  n - (if j < i then 1 else 0) - ka i j * lev s i n - Cc s j

def hi (s : Fin 14) (i : Fin 10) (n : ℤ) : ℤ := Rb s i (i - 1) n / Dm i (i - 1)

def lo (s : Fin 14) (i : Fin 10) (n : ℤ) : ℤ := -(Rb s i (i + 1) n / (-Dm i (i + 1)))

theorem pot_le_iff (s : Fin 14) (i j : Fin 10) (n u : ℤ) :
    pot (par s i (lev s i n) u) j ≤ n - (if j < i then 1 else 0) ↔ Dm i j * u ≤ Rb s i j n := by
  rw [pot_par, Rb]
  constructor <;> intro h <;> linarith

theorem le_hi_iff (s : Fin 14) (i : Fin 10) (n u : ℤ) :
    u ≤ hi s i n ↔ Dm i (i - 1) * u ≤ Rb s i (i - 1) n := by
  rw [hi, Int.le_ediv_iff_mul_le (orient i).1, mul_comm]

theorem lo_le_iff (s : Fin 14) (i : Fin 10) (n u : ℤ) :
    lo s i n ≤ u ↔ Dm i (i + 1) * u ≤ Rb s i (i + 1) n := by
  have hd : 0 < -Dm i (i + 1) := by linarith [(orient i).2]
  rw [lo, neg_le, Int.le_ediv_iff_mul_le hd]
  constructor <;> intro h <;> linarith

theorem ka_self (i : Fin 10) : ka i i = gc i := by
  obtain ⟨h1, h2, -, hb⟩ := prim i
  rw [ka, h1, h2]
  linear_combination (gc i) * hb

theorem Dm_self (i : Fin 10) : Dm i i = 0 := by
  obtain ⟨h1, h2, -, -⟩ := prim i
  rw [Dm, h1, h2]
  ring

theorem pot_par_self (s : Fin 14) (i : Fin 10) (n u : ℤ) (hd : (n - Cc s i) % gc i = 0) :
    pot (par s i (lev s i n) u) i = n := by
  rw [pot_par, ka_self, Dm_self, lev_mul s i n hd]
  ring

/-- From n = 11 on, the points of the interval [lo, hi] are the piece. -/
theorem par_piece (s : Fin 14) (i : Fin 10) (n u : ℤ) (hn : 11 ≤ n)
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
  exact farkas4 (par s i (lev s i n) u) (i - 1) i (i + 1) j _ _ 11 _ _ _ _ ⟨c1, c2, c3, c0⟩ cx cy cc
    (by rw [hi']; exact hh) (by rw [hi']; exact hk) f3 (by rw [hi']; exact hn)

/-- The class constants lie in [-4, 4]: a natural-number check. -/
def cbK : PLift ((allR 14 fun s => allR 10 fun i => Nat.ble (CW s i) 12 && Nat.ble 8 (Nat.add (CW s i) 4)) = true) :=
  ⟨by decide +kernel⟩

theorem Cbound (s : Fin 14) (j : Fin 10) : -4 ≤ Cc s j ∧ Cc s j ≤ 4 := by
  have h := (allR_iff _ _).1 ((allR_iff _ _).1 cbK.down s.val s.isLt) j.val j.isLt
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at h
  rw [C_W]
  omega

/-- The box that holds the sphere F = n. -/
noncomputable def Bx (n : ℤ) : Finset V :=
  Finset.Icc (-(1 * n + 4)) (1 * n + 4) ×ˢ
    (Finset.Icc (-(1 * n + 4)) (1 * n + 4) ×ˢ Finset.univ)

/-! Weighted pairs of facets whose gradients add up to a multiple of an axis direction. -/

def box_pairsK : PLift (1 * Ac 4 + 1 * Ac 5 = 6 ∧ 1 * Bc 4 + 1 * Bc 5 = 0 ∧
    1 * Ac 0 + 1 * Ac 9 = (-6) ∧ 1 * Bc 0 + 1 * Bc 9 = 0 ∧
    1 * Ac 7 + 0 * Ac 7 = 0 ∧ 1 * Bc 7 + 0 * Bc 7 = 5 ∧
    1 * Ac 2 + 0 * Ac 2 = 0 ∧ 1 * Bc 2 + 0 * Bc 2 = (-5)) :=
  ⟨by decide +kernel⟩

theorem box_pairs : 1 * Ac 4 + 1 * Ac 5 = 6 ∧ 1 * Bc 4 + 1 * Bc 5 = 0 ∧
    1 * Ac 0 + 1 * Ac 9 = (-6) ∧ 1 * Bc 0 + 1 * Bc 9 = 0 ∧
    1 * Ac 7 + 0 * Ac 7 = 0 ∧ 1 * Bc 7 + 0 * Bc 7 = 5 ∧
    1 * Ac 2 + 0 * Ac 2 = 0 ∧ 1 * Bc 2 + 0 * Bc 2 = (-5) := box_pairsK.down

/-- Each weighted pair of facets bounds one coordinate by F. -/
theorem coord_le (x y : ℤ) (s : Fin 14) :
    6 * x ≤ 2 * F (x, y, s) + 8 ∧
    6 * (-x) ≤ 2 * F (x, y, s) + 8 ∧
    5 * y ≤ 1 * F (x, y, s) + 4 ∧
    5 * (-y) ≤ 1 * F (x, y, s) + 4 := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := box_pairs
  have e0 : 1 * pot (x, y, s) 4 + 1 * pot (x, y, s) 5 =
      6 * x + 1 * Cc s 4 + 1 * Cc s 5 := by
    simp only [pot]; linear_combination x * p1 + y * p2
  have q0 := le_F (x, y, s) 4
  have r0 := le_F (x, y, s) 5
  have k0 := Cbound s 4
  have l0 := Cbound s 5
  have e1 : 1 * pot (x, y, s) 0 + 1 * pot (x, y, s) 9 =
      6 * (-x) + 1 * Cc s 0 + 1 * Cc s 9 := by
    simp only [pot]; linear_combination x * p3 + y * p4
  have q1 := le_F (x, y, s) 0
  have r1 := le_F (x, y, s) 9
  have k1 := Cbound s 0
  have l1 := Cbound s 9
  have e2 : 1 * pot (x, y, s) 7 + 0 * pot (x, y, s) 7 =
      5 * y + 1 * Cc s 7 + 0 * Cc s 7 := by
    simp only [pot]; linear_combination x * p5 + y * p6
  have q2 := le_F (x, y, s) 7
  have r2 := le_F (x, y, s) 7
  have k2 := Cbound s 7
  have l2 := Cbound s 7
  have e3 : 1 * pot (x, y, s) 2 + 0 * pot (x, y, s) 2 =
      5 * (-y) + 1 * Cc s 2 + 0 * Cc s 2 := by
    simp only [pot]; linear_combination x * p7 + y * p8
  have q3 := le_F (x, y, s) 2
  have r3 := le_F (x, y, s) 2
  have k3 := Cbound s 2
  have l3 := Cbound s 2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem mem_Bx (v : V) (n : ℤ) (h : F v ≤ n) : v ∈ Bx n := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨b1, b2, b3, b4⟩ := coord_le x y s
  have h0 := F_nonneg (x, y, s)
  simp only [Bx, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true]
  omega

/-- The piece of the sphere F = n with class s and first maximal facet i. -/
noncomputable def PF (s : Fin 14) (i : Fin 10) (n : ℤ) : Finset V :=
  (Bx n).filter (fun v => v.2.2 = s ∧ F v = n ∧ fi v = i)

theorem piece_eq (s : Fin 14) (i : Fin 10) (n : ℤ) (hn : 11 ≤ n) :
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
def inner (s : Fin 14) (i : Fin 10) (n : ℤ) : ℤ :=
  if (n - Cc s i) % gc i = 0 then hi s i n + 1 - lo s i n else 0

theorem card_piece (s : Fin 14) (i : Fin 10) (n : ℤ) (hn : 11 ≤ n) :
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

theorem cnt_eq_sum (n : ℤ) : cnt n = ∑ p : Fin 14 × Fin 10, (PF p.1 p.2 n).card := by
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
def S (n : ℤ) : ℤ := ∑ p : Fin 14 × Fin 10, inner p.1 p.2 n

/-! Shifting n by 30 = gc i * Lq i moves each quotient of a piece length by an integer. -/

def LqV (k : ℕ) : ℕ := ctabN 753492752122 4 k

def LqN (k : ℕ) : ℤ := (LqV k : ℤ)

def Lq (i : Fin 10) : ℤ := LqN i.val

def mhV (k : ℕ) : ℕ := ctabN 141154741923987 5 k

def mhN (k : ℕ) : ℤ := (mhV k : ℤ) - 9

def mh (i : Fin 10) : ℤ := mhN i.val

def mkV (k : ℕ) : ℕ := ctabN 1097549740208 4 k

def mkN (k : ℕ) : ℤ := (mkV k : ℤ) - 5

def mk (i : Fin 10) : ℤ := mkN i.val

def shift_okK : PLift (∀ i : Fin 10, (30 : ℤ) = gc i * Lq i ∧ 30 - ka i (i - 1) * Lq i = Dm i (i - 1) * mh i ∧ 30 - ka i (i + 1) * Lq i = (-Dm i (i + 1)) * mk i) :=
  ⟨by decide +kernel⟩

theorem shift_ok : ∀ i : Fin 10, (30 : ℤ) = gc i * Lq i ∧ 30 - ka i (i - 1) * Lq i = Dm i (i - 1) * mh i ∧ 30 - ka i (i + 1) * Lq i = (-Dm i (i + 1)) * mk i := shift_okK.down

theorem inner_shift (s : Fin 14) (i : Fin 10) (n : ℤ) :
    inner s i (n + 30) = inner s i n + (if (n - Cc s i) % gc i = 0 then mh i + mk i else 0) := by
  obtain ⟨e0, e1, e2⟩ := shift_ok i
  have hg := (prim i).2.2.1
  have hx : n + 30 - Cc s i = (n - Cc s i) + gc i * Lq i := by linear_combination e0
  have hm : (n + 30 - Cc s i) % gc i = (n - Cc s i) % gc i := by
    rw [hx, Int.add_mul_emod_self_left]
  have hl : lev s i (n + 30) = lev s i n + Lq i := by
    rw [lev, lev, hx, Int.add_mul_ediv_left _ _ (ne_of_gt hg)]
  have r1 : Rb s i (i - 1) (n + 30) = Rb s i (i - 1) n + Dm i (i - 1) * mh i := by
    rw [← e1]; simp only [Rb, hl]; ring
  have r2 : Rb s i (i + 1) (n + 30) = Rb s i (i + 1) n + (-Dm i (i + 1)) * mk i := by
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
  ∑ q : Fin 14 × Fin 10, (if (n - Cc q.1 q.2) % gc q.2 = 0 then mh q.2 + mk q.2 else 0)

theorem S_shift (n : ℤ) : S (n + 30) = S n + Gs n := by
  simp only [S, Gs, inner_shift, Finset.sum_add_distrib]

theorem Gs_periodic (x q : ℤ) : Gs (x + 30 * q) = Gs x := by
  simp only [Gs]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have e : x + 30 * q - Cc r.1 r.2 = (x - Cc r.1 r.2) + gc r.2 * (Lq r.2 * q) := by
    linear_combination q * (shift_ok r.2).1
  rw [e, Int.add_mul_emod_self_left]

/-! ## The period in natural numbers

On the line of facet i a piece length is (uh i c + vh)/dh i + (uk i c + vk)/dk i + 1 at level c. From
the window start, n = 11 + r with r < 30: the level is QQ - 0 + tauN with tauN = (PP + r) / gc i, on
the levels with gc i ∣ PP + r, and the two numerators plus dh i WH, dk i WK are the natural numbers
numH, numK (`piece_facts`, `inner_nat`). -/

def uhPV (k : ℕ) : ℕ := ctabN 2293830 3 k

def uhMV (k : ℕ) : ℕ := ctabN 463300 2 k

def ukPV (k : ℕ) : ℕ := ctabN 841507920 3 k

def ukMV (k : ℕ) : ℕ := ctabN 33 1 k

def dhV (k : ℕ) : ℕ := ctabN 357509790 3 k

def dkV (k : ℕ) : ℕ := ctabN 861234858 3 k

def mhkV (k : ℕ) : ℕ := ctabN 700896141 3 k

def uh (i : Fin 10) : ℤ := (uhPV i.val : ℤ) - uhMV i.val

def uk (i : Fin 10) : ℤ := (ukPV i.val : ℤ) - ukMV i.val

def dh (i : Fin 10) : ℤ := dhV i.val

def dk (i : Fin 10) : ℤ := dkV i.val

def tab_facetK : PLift (∀ i : Fin 10, uh i = gc i - ka i (i - 1) ∧ dh i = Dm i (i - 1) ∧ uk i = gc i - ka i (i + 1) ∧ dk i = -Dm i (i + 1) ∧ (mhkV i.val : ℤ) = mh i + mk i) :=
  ⟨by decide +kernel⟩

theorem tab_facet : ∀ i : Fin 10, uh i = gc i - ka i (i - 1) ∧ dh i = Dm i (i - 1) ∧ uk i = gc i - ka i (i + 1) ∧ dk i = -Dm i (i + 1) ∧ (mhkV i.val : ℤ) = mh i + mk i := tab_facetK.down

def PP (s i : ℕ) : ℕ := ctabN 677024925192509192313048483024302177035604572250026496329387507783633248068194440194522423128541378787952577889007731552288841 3 (Nat.add i (Nat.mul 10 s))

def QQ (s i : ℕ) : ℕ := ctabN 1241089138177796687358304935511713581837344251946819349924728425448752603859764637854236945756672923419718579140761051190414507 3 (Nat.add i (Nat.mul 10 s))

def AH (s i : ℕ) : ℕ := ctabN 185090006211084658228570905800690098568572174269617499965343695317902235118465731695567884843404592046951810334272024975416029447912323140217453178399513495499438770008911471804665259787108563103686662909068370 5 (Nat.add i (Nat.mul 10 s))

def AK (s i : ℕ) : ℕ := ctabN 3015703270273261114705055001225909359325815020946346644483869837388569518026648095874291530141470638485107940889912835234673131650268864394715243283652323889421467775675515314476657295112951083057825177059855680 5 (Nat.add i (Nat.mul 10 s))

def WH (s i : ℕ) : ℕ := ctabN 2079032602301656148323316017405771020202560481068824087313422727819138923099342913540424024425707262672847343063028485259441910231382211615998906930489089497723438682240 4 (Nat.add i (Nat.mul 10 s))

def WK (s i : ℕ) : ℕ := ctabN 25193941276256623956980551764936110661057574169928156863985186901007157642129381068651833214871713968936143411566297689942641575736119573669122762432357173047590918 4 (Nat.add i (Nat.mul 10 s))

/-- The constants of every piece at the window start, a natural-number check. -/
noncomputable def pieceOK : Bool :=
  allR 14 fun s => allR 10 fun i =>
    Nat.blt (PP s i) (gcV i) &&
    Nat.beq 19 (Nat.add (Nat.add (Nat.mul (gcV i) (QQ s i)) (PP s i)) (CW s i)) &&
    Nat.beq (Nat.add (Nat.add (Nat.add (Nat.add (AH s i) (Nat.mul (uhMV i) (QQ s i))) (CW s (prevF i))) (ehV i)) (Nat.mul (uhMV i) (LqV i)))
      (Nat.add (Nat.add (Nat.mul (uhPV i) (QQ s i)) (CW s i)) (Nat.mul (dhV i) (WH s i))) &&
    Nat.beq (Nat.add (Nat.add (Nat.add (Nat.add (AK s i) (Nat.mul (ukMV i) (QQ s i))) (CW s (nextF i))) (ekV i)) (Nat.mul (ukMV i) (LqV i)))
      (Nat.add (Nat.add (Nat.mul (ukPV i) (QQ s i)) (CW s i)) (Nat.mul (dkV i) (WK s i)))

def pieceOK_eqK : PLift (pieceOK = true) :=
  ⟨by decide +kernel⟩

theorem pieceOK_eq : pieceOK = true := pieceOK_eqK.down

theorem piece_facts (s : Fin 14) (i : Fin 10) :
    PP s.val i.val < gcV i.val ∧
    (11 : ℤ) - Cc s i = gc i * ((QQ s.val i.val : ℤ) - 0) + PP s.val i.val ∧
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

/-- Piece (s, i) at n = 11 + r: the level step, whether the level has points, the two numerators
shifted by WH and WK, and the length plus WH + WK. -/
def tauN (s i r : ℕ) : ℕ := Nat.div (Nat.add (PP s i) r) (gcV i)

def divN (s i r : ℕ) : Bool := Nat.beq (Nat.mod (Nat.add (PP s i) r) (gcV i)) 0

def numH (s i r : ℕ) : ℕ :=
  Nat.add (Nat.add (AH s i) (Nat.mul (uhPV i) (tauN s i r))) (Nat.mul (uhMV i) (Nat.sub (LqV i) (tauN s i r)))

def numK (s i r : ℕ) : ℕ :=
  Nat.add (Nat.add (AK s i) (Nat.mul (ukPV i) (tauN s i r))) (Nat.mul (ukMV i) (Nat.sub (LqV i) (tauN s i r)))

def lenN (s i r : ℕ) : ℕ := Nat.add (Nat.add (Nat.div (numH s i r) (dhV i)) (Nat.div (numK s i r) (dkV i))) 1

def wN (s i : ℕ) : ℕ := Nat.add (WH s i) (WK s i)

/-- The length of piece (s, i) at 11 + r from its natural-number form. -/
def innerZ (s i r : ℕ) : ℤ := if divN s i r = true then (lenN s i r : ℤ) - (wN s i : ℤ) else 0

theorem ediv_shift (X : ℤ) (N W d : ℕ) (hd : 0 < d) (h : X + d * W = N) :
    X / d = ((N / d : ℕ) : ℤ) - W := by
  rw [Int.natCast_ediv, show X = (N : ℤ) + (-(W : ℤ)) * d by linear_combination h,
    Int.add_mul_ediv_right _ _ (by exact_mod_cast hd.ne')]
  ring

theorem div_nat (s : Fin 14) (i : Fin 10) (r : ℕ) :
    ((11 : ℤ) + r - Cc s i) % gc i = 0 ↔ divN s.val i.val r = true := by
  obtain ⟨-, hQ, -, -⟩ := piece_facts s i
  rw [show (11 : ℤ) + r - Cc s i = ((PP s.val i.val + r : ℕ) : ℤ) + gc i * ((QQ s.val i.val : ℤ) - 0) by
    push_cast; linear_combination hQ, Int.add_mul_emod_self_left]
  simp only [divN, Nat.beq_eq, Nat.add_eq, nmod]
  rw [show gc i = ((gcV i.val : ℕ) : ℤ) from rfl, ← Int.natCast_emod, Nat.cast_eq_zero]

theorem inner_nat (s : Fin 14) (i : Fin 10) (r : ℕ) (hr : r < 30) :
    inner s i ((11 : ℤ) + r) = innerZ s.val i.val r := by
  obtain ⟨hP, hQ, hAh, hAk⟩ := piece_facts s i
  obtain ⟨f1, f2, f3, f4, -⟩ := tab_facet i
  obtain ⟨o1, o2⟩ := orient i
  have hL : (30 : ℤ) = gc i * Lq i := (shift_ok i).1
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
      have h2 : 30 = gcV i.val * LqV i.val := by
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
    have hl : lev s i ((11 : ℤ) + r) = ((QQ s.val i.val : ℤ) - 0) + tauN s.val i.val r := by
      rw [lev, show (11 : ℤ) + r - Cc s i = gc i * (((QQ s.val i.val : ℤ) - 0) + tauN s.val i.val r) by
        linear_combination hQ + hτg, Int.mul_ediv_cancel_left _ (ne_of_gt (prim i).2.2.1)]
    have hka : ka i (i - 1) = gc i - uh i := by linarith
    have hkb : ka i (i + 1) = gc i - uk i := by linarith
    have kh : Rb s i (i - 1) ((11 : ℤ) + r) + (dhV i.val : ℤ) * (WH s.val i.val : ℤ) =
        (numH s.val i.val r : ℤ) := by
      simp only [numH, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
      push_cast [Nat.cast_sub hτ]
      rw [Rb, hl, hka]
      simp only [uh, dh] at hAh ⊢
      linear_combination hQ + hτg - hAh
    have kk : Rb s i (i + 1) ((11 : ℤ) + r) + (dkV i.val : ℤ) * (WK s.val i.val : ℤ) =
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

def dtabV (k : ℕ) : ℕ := ctabN 1135892758777791956979536927103625953997434625586309907508925979418729108 8 k

def tblV (k : ℕ) : ℕ := ctabN 1135730044261479467987110645858739149673855958362159464926864301123242246 8 k

def initV (k : ℕ) : ℕ := ctabN 1 1 k

/-- The step of the closed form at residue t mod 30. -/
def dv (t : ℕ) : ℕ := dtabV (t % 30)

/-- The sequence in closed form: b(n + 30) = b(n) + dv (n - 1) for n ≥ 1. -/
def b (n : ℕ) : ℕ :=
  if n < 1 then initV n else dv (n - 1) * ((n - 1) / 30) + tblV ((n - 1) % 30)

theorem b_step (n : ℕ) (hn : 1 ≤ n) : b (n + 30) = b n + dv (n - 1) := by
  rw [b, b, if_neg (show ¬ (n + 30 < 1) by omega), if_neg (show ¬ (n < 1) by omega),
    show n + 30 - 1 = n - 1 + 30 by omega, dv, dv, Nat.add_mod_right,
    Nat.add_div_right _ (by norm_num : 0 < 30)]
  ring

theorem b_shift (n : ℕ) (hn : 1 ≤ n) : b (n + 30) = b n + 1 * dv (n - 1) := by
  rw [b, b, if_neg (show ¬ (n + 30 < 1) by omega), if_neg (show ¬ (n < 1) by omega),
    show n + 30 - 1 = n - 1 + 30 * 1 by omega, dv, dv, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 30)]
  ring

/-- b on the residue class of 1 + j mod 30. -/
theorem b_res (k j : ℕ) (hj : j < 30) : b (30 * k + (1 + j)) = dv j * k + tblV j := by
  rw [b, if_neg (show ¬ (30 * k + (1 + j) < 1) by omega),
    show 30 * k + (1 + j) - 1 = j + 30 * k by omega, dv, dv, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 30), Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt hj]
  ring

/-- The window at n = 11 + r: every piece length is nonnegative, the closed form agrees with b, and
the growth over 30 terms agrees with the steps. -/
noncomputable def periodR (r : ℕ) : Bool :=
  (allR 14 fun s => allR 10 fun i => !divN s i r || Nat.ble (wN s i) (lenN s i r)) &&
    Nat.beq (sumR 14 fun s => sumR 10 fun i => cond (divN s i r) (Nat.sub (lenN s i r) (wN s i)) 0)
      (b (Nat.add 11 r)) &&
    Nat.beq (sumR 14 fun s => sumR 10 fun i => cond (divN s i r) (mhkV i) 0)
      (Nat.mul 1 (dv (Nat.add 10 r)))

/-! The window n = 11, ..., 40, checked by the kernel in pieces of consecutive levels. -/

def periodK0 : PLift (allI 0 10 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK1 : PLift (allI 10 10 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK2 : PLift (allI 20 10 periodR = true) :=
  ⟨by decide +kernel⟩

theorem period_facts (r : ℕ) (hr : r < 30) :
    (∀ s, s < 14 → ∀ i, i < 10 → divN s i r = true → wN s i ≤ lenN s i r) ∧
    (sumR 14 fun s => sumR 10 fun i => cond (divN s i r) (lenN s i r - wN s i) 0) = b (11 + r) ∧
    (sumR 14 fun s => sumR 10 fun i => cond (divN s i r) (mhkV i) 0) = 1 * dv (10 + r) := by
  have h : periodR r = true := by
    rcases (show r < 10 ∨ (10 ≤ r ∧ r < 20) ∨ 20 ≤ r by omega) with h | h | h
    · exact allI_get _ _ _ periodK0.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK1.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK2.down r (by omega) (by omega)
  simp only [periodR, Bool.and_eq_true, Nat.beq_eq, Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun s hs i hi hd => ?_, h2, h3⟩
  have h4 := (allR_iff _ _).1 ((allR_iff _ _).1 h1 s hs) i hi
  rw [hd] at h4
  simpa using h4

theorem innerZ_eq (s i r : ℕ) (hs : s < 14) (hi : i < 10) (hr : r < 30) :
    innerZ s i r = ((cond (divN s i r) (lenN s i r - wN s i) 0 : ℕ) : ℤ) := by
  rw [innerZ]
  cases hd : divN s i r
  · simp
  · rw [if_pos rfl, cond_true, Nat.cast_sub ((period_facts r hr).1 s hs i hi hd)]

theorem sumR2 (f : ℕ → ℕ → ℕ) :
    ((sumR 14 fun s => sumR 10 fun i => f s i : ℕ) : ℤ) = ∑ q : Fin 14 × Fin 10, (f q.1.val q.2.val : ℤ) := by
  rw [Fintype.sum_prod_type, sumR_eq, Nat.cast_sum,
    ← Fin.sum_univ_eq_sum_range (fun s => ((sumR 10 fun i => f s i : ℕ) : ℤ)) 14]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [sumR_eq, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range (fun i => (f s.val i : ℤ)) 10]

theorem S_window (r : ℕ) (hr : r < 30) : S ((11 : ℤ) + r) = b (11 + r) := by
  have h := congrArg (Nat.cast : ℕ → ℤ) (period_facts r hr).2.1
  rw [sumR2] at h
  rw [← h, S]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [inner_nat q.1 q.2 r hr, innerZ_eq _ _ _ q.1.isLt q.2.isLt hr]

theorem Gs_window (r : ℕ) (hr : r < 30) : Gs ((11 : ℤ) + r) = ((1 * dv (10 + r) : ℕ) : ℤ) := by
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

/-- Every piece length is nonnegative from n = 11 on: checked on one period, then shifted. -/
theorem inner_nonneg (s : Fin 14) (i : Fin 10) (n : ℤ) (hn : 11 ≤ n) : 0 ≤ inner s i n := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 11 + t := ⟨(n - 11).toNat, by omega⟩
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ht : t < 30
    · rw [inner_nat s i t ht, innerZ_eq _ _ _ s.isLt i.isLt ht]
      exact Nat.cast_nonneg _
    · have := ih (t - 30) (by omega) (by omega)
      have e : (11 : ℤ) + t = (11 + (t - 30 : ℕ)) + 30 := by
        push_cast [Nat.cast_sub (by omega : 30 ≤ t)]; ring
      rw [e, inner_shift]
      have hpos : 0 ≤ mh i + mk i := by
        rw [← (tab_facet i).2.2.2.2]
        exact Nat.cast_nonneg _
      split_ifs <;> linarith

theorem cnt_eq_S (n : ℤ) (hn : 11 ≤ n) : (cnt n : ℤ) = S n := by
  rw [cnt_eq_sum, S, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [card_piece p.1 p.2 n hn]
  exact Int.toNat_of_nonneg (inner_nonneg p.1 p.2 n hn)

/-- The growth of b over 30 terms is that of S, from the window by periodicity. -/
theorem grow (n : ℕ) (hn : 11 ≤ n) : (1 : ℤ) * (dv (n - 1) : ℤ) = Gs n := by
  have hr : (n - 11) % 30 < 30 := Nat.mod_lt _ (by norm_num)
  have e1 : (n : ℤ) = ((11 : ℤ) + (((n - 11) % 30 : ℕ) : ℤ)) + 30 * (((n - 11) / 30 : ℕ) : ℤ) := by
    omega
  have e2 : dv (n - 1) = dv (10 + (n - 11) % 30) := by
    simp only [dv]
    congr 1
    omega
  rw [e1, Gs_periodic, Gs_window _ hr, e2]
  push_cast
  ring

theorem S_eq_b (n : ℕ) (hn : 11 ≤ n) : S n = b n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 41
    · obtain ⟨r, rfl⟩ : ∃ r, n = 11 + r := ⟨n - 11, by omega⟩
      push_cast
      exact S_window r (by omega)
    · have h1 := ih (n - 30) (by omega) (by omega)
      have h2 := S_shift ((n - 30 : ℕ) : ℤ)
      have h3 := b_shift (n - 30) (by omega)
      have h4 := grow (n - 30) (by omega)
      rw [show n - 30 + 30 = n by omega] at h3
      rw [show ((n - 30 : ℕ) : ℤ) + 30 = n by omega] at h2
      rw [h2, h1, h3]
      push_cast
      linarith

/-! ## The small spheres

The points with F ≤ 10 lie in the box -4 ≤ x ≤ 4, -2 ≤ y ≤ 2 (`small_box`). In natural-number
coordinates a = x + 4, b = y + 2 every potential is PtN - NtN (`pot_box`), so F is their largest
difference FN (`F_FN`), and the kernel counts the box points on each level (`smallOK`). -/

theorem small_box (x y : ℤ) (s : Fin 14) (h : F (x, y, s) ≤ 10) :
    -4 ≤ x ∧ x ≤ 4 ∧ -2 ≤ y ∧ y ≤ 2 := by
  obtain ⟨b1, b2, b3, b4⟩ := coord_le x y s
  omega

/-- Potential i at the box point ((a : ℤ) - 4, (b : ℤ) - 2, s) is PtN i a b s - NtN i a b. -/
def PtN (i a b s : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.mul (AW i) a) 48) (Nat.mul (BW i) b)) (CW s i)

def NtN (i a b : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.mul (AW i) 4) (Nat.mul (BW i) 2)) 8) (Nat.add (Nat.mul 8 a) (Nat.mul 8 b))

theorem pot_box (a b : ℕ) (s : Fin 14) (i : Fin 10) :
    pot ((a : ℤ) - 4, (b : ℤ) - 2, s) i = (PtN i.val a b s.val : ℤ) - NtN i.val a b := by
  simp only [pot, PtN, NtN, A_W, B_W, C_W, Nat.add_eq, Nat.mul_eq]
  push_cast
  ring

/-- F at the box point (a, b, s), in natural numbers. -/
noncomputable def FN (a b s : ℕ) : ℕ := maxR 10 fun i => Nat.sub (PtN i a b s) (NtN i a b)

theorem F_FN (a b : ℕ) (s : Fin 14) : F ((a : ℤ) - 4, (b : ℤ) - 2, s) = (FN a b s.val : ℤ) := by
  have h0 := F_nonneg ((a : ℤ) - 4, (b : ℤ) - 2, s)
  simp only [FN, Nat.sub_eq]
  apply le_antisymm
  · obtain ⟨k, hk⟩ := F_attained ((a : ℤ) - 4, (b : ℤ) - 2, s)
    have h1 := pot_box a b s k
    have h2 := le_maxR 10 (fun i => PtN i a b s.val - NtN i a b) k.val k.isLt
    omega
  · have h3 : (maxR 10 fun i => PtN i a b s.val - NtN i a b) ≤
        (F ((a : ℤ) - 4, (b : ℤ) - 2, s)).toNat := by
      apply maxR_le
      intro k hk
      have h1 : pot ((a : ℤ) - 4, (b : ℤ) - 2, s) ⟨k, hk⟩ = (PtN k a b s.val : ℤ) - NtN k a b :=
        pot_box a b s ⟨k, hk⟩
      have h2 := le_F ((a : ℤ) - 4, (b : ℤ) - 2, s) ⟨k, hk⟩
      omega
    omega

/-- The number of box points with FN = f. -/
noncomputable def cntB (f : ℕ) : ℕ :=
  sumR 9 fun a => sumR 5 fun b => sumR 14 fun s => cond (Nat.beq (FN a b s) f) 1 0

/-- The small sphere f agrees with b. -/
noncomputable def smallR (f : ℕ) : Bool := Nat.beq (cntB f) (b f)

/-! The small spheres 0 .. 10, checked by the kernel in pieces of consecutive levels. -/

def smallK0 : PLift (allI 0 11 smallR = true) :=
  ⟨by decide +kernel⟩

theorem small_eq (n : ℕ) (h1 : 0 ≤ n) (h2 : n < 11) : cntB n = b n := by
  have h : smallR n = true := by
    exact allI_get _ _ _ smallK0.down n (by omega) (by omega)
  simpa only [smallR, Nat.beq_eq] using h

/-- The box points by natural-number coordinates. -/
def ib (q : ℕ × ℕ × Fin 14) : V := ((q.1 : ℤ) - 4, (q.2.1 : ℤ) - 2, q.2.2)

theorem ib_inj : Function.Injective ib := by
  rintro ⟨a, b, s⟩ ⟨a', b', s'⟩ h
  simp only [ib, Prod.mk.injEq] at h
  obtain ⟨h1, h2, rfl⟩ := h
  have e1 : a = a' := by omega
  have e2 : b = b' := by omega
  rw [e1, e2]

theorem cnt_small (f : ℕ) (hf : f ≤ 10) : cnt f = cntB f := by
  have hs : {v : V | F v = (f : ℤ)} = ↑(((Finset.range 9 ×ˢ (Finset.range 5 ×ˢ Finset.univ)).filter
      (fun q : ℕ × ℕ × Fin 14 => FN q.1 q.2.1 q.2.2.val = f)).image ib) := by
    ext ⟨x, y, s⟩
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_filter, Set.mem_image, Finset.mem_product,
      Finset.mem_range, Finset.mem_univ, and_true, Prod.exists]
    constructor
    · intro h
      obtain ⟨hx1, hx2, hy1, hy2⟩ := small_box x y s (by omega)
      refine ⟨(x + 4).toNat, (y + 2).toNat, s, ⟨⟨by omega, by omega⟩, ?_⟩, ?_⟩
      · have e := F_FN (x + 4).toNat (y + 2).toNat s
        rw [show (((x + 4).toNat : ℕ) : ℤ) - 4 = x by omega,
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
  rw [sumR_eq, ← Fin.sum_univ_eq_sum_range (fun s => cond (Nat.beq (FN a b s) f) 1 0) 14]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  dsimp only
  cases h : Nat.beq (FN a b s.val) f
  · rw [if_neg (Nat.ne_of_beq_eq_false h)]
    rfl
  · rw [if_pos (Nat.eq_of_beq_eq_true h)]
    rfl

/-! ## The coordination sequence

`a n` counts the level set F = n (`a_eq_cnt`, from `dist_eq`). The terms below 11 are counted in the
box, those from 11 on are S(n), and both agree with the closed form b (`a_eq_b`). The step from n to
n + 30, the closed form per residue (`a_closed`), the controls, the recurrence and the g.f. follow,
their base cases checked by the kernel on b. -/

/-- The sphere of radius n in the graph is the level set F = n. -/
theorem a_eq_cnt (n : ℕ) : a n = cnt n := by
  rw [a, cnt]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, dist_eq]
  have := F_nonneg v
  omega

theorem a_eq_S (n : ℕ) (hn : 11 ≤ n) : (a n : ℤ) = S n := by
  rw [a_eq_cnt]
  exact cnt_eq_S n (by exact_mod_cast hn)

/-- The coordination sequence in closed form. -/
theorem a_eq_b (n : ℕ) : a n = b n := by
  rcases (show n < 11 ∨ 11 ≤ n by omega) with h | h
  · rw [a_eq_cnt, cnt_small _ (by omega)]
    exact small_eq n (by omega) h
  · have h1 := a_eq_S n h
    rw [S_eq_b n h] at h1
    exact_mod_cast h1

/-- The step a(n + 30) = a(n) + dv (n - 1) for n ≥ 1. -/
theorem a_step (n : ℕ) (hn : 1 ≤ n) : a (n + 30) = a n + dv (n - 1) := by
  rw [a_eq_b, a_eq_b]
  exact b_step n hn

/-! The steps and the values on one period, by the kernel in pieces of 8 residues, and the closed form
per residue on each piece. -/

def closedK0 : PLift (dv 0 = 148 ∧ tblV 0 = 6 ∧ dv 1 = 154 ∧ tblV 1 = 9 ∧ dv 2 = 164 ∧ tblV 2 = 17 ∧ dv 3 = 148 ∧ tblV 3 = 20 ∧ dv 4 = 154 ∧ tblV 4 = 24 ∧ dv 5 = 158 ∧ tblV 5 = 32 ∧ dv 6 = 154 ∧ tblV 6 = 37 ∧ dv 7 = 154 ∧ tblV 7 = 41) :=
  ⟨by decide +kernel⟩

def closedK1 : PLift (dv 8 = 158 ∧ tblV 8 = 48 ∧ dv 9 = 154 ∧ tblV 9 = 52 ∧ dv 10 = 148 ∧ tblV 10 = 52 ∧ dv 11 = 164 ∧ tblV 11 = 65 ∧ dv 12 = 154 ∧ tblV 12 = 69 ∧ dv 13 = 148 ∧ tblV 13 = 68 ∧ dv 14 = 164 ∧ tblV 14 = 82 ∧ dv 15 = 148 ∧ tblV 15 = 80) :=
  ⟨by decide +kernel⟩

def closedK2 : PLift (dv 16 = 154 ∧ tblV 16 = 85 ∧ dv 17 = 164 ∧ tblV 17 = 99 ∧ dv 18 = 148 ∧ tblV 18 = 96 ∧ dv 19 = 154 ∧ tblV 19 = 102 ∧ dv 20 = 158 ∧ tblV 20 = 110 ∧ dv 21 = 154 ∧ tblV 21 = 113 ∧ dv 22 = 154 ∧ tblV 22 = 117 ∧ dv 23 = 158 ∧ tblV 23 = 126) :=
  ⟨by decide +kernel⟩

def closedK3 : PLift (dv 24 = 154 ∧ tblV 24 = 130 ∧ dv 25 = 148 ∧ tblV 25 = 128 ∧ dv 26 = 164 ∧ tblV 26 = 147 ∧ dv 27 = 154 ∧ tblV 27 = 145 ∧ dv 28 = 148 ∧ tblV 28 = 142 ∧ dv 29 = 164 ∧ tblV 29 = 164) :=
  ⟨by decide +kernel⟩

theorem a_closed0 (k : ℕ) :
    a (30 * k + 1) = 148 * k + 6 ∧
    a (30 * k + 2) = 154 * k + 9 ∧
    a (30 * k + 3) = 164 * k + 17 ∧
    a (30 * k + 4) = 148 * k + 20 ∧
    a (30 * k + 5) = 154 * k + 24 ∧
    a (30 * k + 6) = 158 * k + 32 ∧
    a (30 * k + 7) = 154 * k + 37 ∧
    a (30 * k + 8) = 154 * k + 41 := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15⟩ := closedK0.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 30 * k + 1 = 30 * k + (1 + 0) from rfl, b_res k 0 (by decide), c0, c1]
  · rw [show 30 * k + 2 = 30 * k + (1 + 1) from rfl, b_res k 1 (by decide), c2, c3]
  · rw [show 30 * k + 3 = 30 * k + (1 + 2) from rfl, b_res k 2 (by decide), c4, c5]
  · rw [show 30 * k + 4 = 30 * k + (1 + 3) from rfl, b_res k 3 (by decide), c6, c7]
  · rw [show 30 * k + 5 = 30 * k + (1 + 4) from rfl, b_res k 4 (by decide), c8, c9]
  · rw [show 30 * k + 6 = 30 * k + (1 + 5) from rfl, b_res k 5 (by decide), c10, c11]
  · rw [show 30 * k + 7 = 30 * k + (1 + 6) from rfl, b_res k 6 (by decide), c12, c13]
  · rw [show 30 * k + 8 = 30 * k + (1 + 7) from rfl, b_res k 7 (by decide), c14, c15]

theorem a_closed1 (k : ℕ) :
    a (30 * k + 9) = 158 * k + 48 ∧
    a (30 * k + 10) = 154 * k + 52 ∧
    a (30 * k + 11) = 148 * k + 52 ∧
    a (30 * k + 12) = 164 * k + 65 ∧
    a (30 * k + 13) = 154 * k + 69 ∧
    a (30 * k + 14) = 148 * k + 68 ∧
    a (30 * k + 15) = 164 * k + 82 ∧
    a (30 * k + 16) = 148 * k + 80 := by
  obtain ⟨c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31⟩ := closedK1.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 30 * k + 9 = 30 * k + (1 + 8) from rfl, b_res k 8 (by decide), c16, c17]
  · rw [show 30 * k + 10 = 30 * k + (1 + 9) from rfl, b_res k 9 (by decide), c18, c19]
  · rw [show 30 * k + 11 = 30 * k + (1 + 10) from rfl, b_res k 10 (by decide), c20, c21]
  · rw [show 30 * k + 12 = 30 * k + (1 + 11) from rfl, b_res k 11 (by decide), c22, c23]
  · rw [show 30 * k + 13 = 30 * k + (1 + 12) from rfl, b_res k 12 (by decide), c24, c25]
  · rw [show 30 * k + 14 = 30 * k + (1 + 13) from rfl, b_res k 13 (by decide), c26, c27]
  · rw [show 30 * k + 15 = 30 * k + (1 + 14) from rfl, b_res k 14 (by decide), c28, c29]
  · rw [show 30 * k + 16 = 30 * k + (1 + 15) from rfl, b_res k 15 (by decide), c30, c31]

theorem a_closed2 (k : ℕ) :
    a (30 * k + 17) = 154 * k + 85 ∧
    a (30 * k + 18) = 164 * k + 99 ∧
    a (30 * k + 19) = 148 * k + 96 ∧
    a (30 * k + 20) = 154 * k + 102 ∧
    a (30 * k + 21) = 158 * k + 110 ∧
    a (30 * k + 22) = 154 * k + 113 ∧
    a (30 * k + 23) = 154 * k + 117 ∧
    a (30 * k + 24) = 158 * k + 126 := by
  obtain ⟨c32, c33, c34, c35, c36, c37, c38, c39, c40, c41, c42, c43, c44, c45, c46, c47⟩ := closedK2.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 30 * k + 17 = 30 * k + (1 + 16) from rfl, b_res k 16 (by decide), c32, c33]
  · rw [show 30 * k + 18 = 30 * k + (1 + 17) from rfl, b_res k 17 (by decide), c34, c35]
  · rw [show 30 * k + 19 = 30 * k + (1 + 18) from rfl, b_res k 18 (by decide), c36, c37]
  · rw [show 30 * k + 20 = 30 * k + (1 + 19) from rfl, b_res k 19 (by decide), c38, c39]
  · rw [show 30 * k + 21 = 30 * k + (1 + 20) from rfl, b_res k 20 (by decide), c40, c41]
  · rw [show 30 * k + 22 = 30 * k + (1 + 21) from rfl, b_res k 21 (by decide), c42, c43]
  · rw [show 30 * k + 23 = 30 * k + (1 + 22) from rfl, b_res k 22 (by decide), c44, c45]
  · rw [show 30 * k + 24 = 30 * k + (1 + 23) from rfl, b_res k 23 (by decide), c46, c47]

theorem a_closed3 (k : ℕ) :
    a (30 * k + 25) = 154 * k + 130 ∧
    a (30 * k + 26) = 148 * k + 128 ∧
    a (30 * k + 27) = 164 * k + 147 ∧
    a (30 * k + 28) = 154 * k + 145 ∧
    a (30 * k + 29) = 148 * k + 142 ∧
    a (30 * k + 30) = 164 * k + 164 := by
  obtain ⟨c48, c49, c50, c51, c52, c53, c54, c55, c56, c57, c58, c59⟩ := closedK3.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 30 * k + 25 = 30 * k + (1 + 24) from rfl, b_res k 24 (by decide), c48, c49]
  · rw [show 30 * k + 26 = 30 * k + (1 + 25) from rfl, b_res k 25 (by decide), c50, c51]
  · rw [show 30 * k + 27 = 30 * k + (1 + 26) from rfl, b_res k 26 (by decide), c52, c53]
  · rw [show 30 * k + 28 = 30 * k + (1 + 27) from rfl, b_res k 27 (by decide), c54, c55]
  · rw [show 30 * k + 29 = 30 * k + (1 + 28) from rfl, b_res k 28 (by decide), c56, c57]
  · rw [show 30 * k + 30 = 30 * k + (1 + 29) from rfl, b_res k 29 (by decide), c58, c59]

/-- The closed form per residue of n mod 30, for n ≥ 1. -/
theorem a_closed (k : ℕ) :
    a (30 * k + 1) = 148 * k + 6 ∧
    a (30 * k + 2) = 154 * k + 9 ∧
    a (30 * k + 3) = 164 * k + 17 ∧
    a (30 * k + 4) = 148 * k + 20 ∧
    a (30 * k + 5) = 154 * k + 24 ∧
    a (30 * k + 6) = 158 * k + 32 ∧
    a (30 * k + 7) = 154 * k + 37 ∧
    a (30 * k + 8) = 154 * k + 41 ∧
    a (30 * k + 9) = 158 * k + 48 ∧
    a (30 * k + 10) = 154 * k + 52 ∧
    a (30 * k + 11) = 148 * k + 52 ∧
    a (30 * k + 12) = 164 * k + 65 ∧
    a (30 * k + 13) = 154 * k + 69 ∧
    a (30 * k + 14) = 148 * k + 68 ∧
    a (30 * k + 15) = 164 * k + 82 ∧
    a (30 * k + 16) = 148 * k + 80 ∧
    a (30 * k + 17) = 154 * k + 85 ∧
    a (30 * k + 18) = 164 * k + 99 ∧
    a (30 * k + 19) = 148 * k + 96 ∧
    a (30 * k + 20) = 154 * k + 102 ∧
    a (30 * k + 21) = 158 * k + 110 ∧
    a (30 * k + 22) = 154 * k + 113 ∧
    a (30 * k + 23) = 154 * k + 117 ∧
    a (30 * k + 24) = 158 * k + 126 ∧
    a (30 * k + 25) = 154 * k + 130 ∧
    a (30 * k + 26) = 148 * k + 128 ∧
    a (30 * k + 27) = 164 * k + 147 ∧
    a (30 * k + 28) = 154 * k + 145 ∧
    a (30 * k + 29) = 148 * k + 142 ∧
    a (30 * k + 30) = 164 * k + 164 := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7⟩ := a_closed0 k
  obtain ⟨x8, x9, x10, x11, x12, x13, x14, x15⟩ := a_closed1 k
  obtain ⟨x16, x17, x18, x19, x20, x21, x22, x23⟩ := a_closed2 k
  obtain ⟨x24, x25, x26, x27, x28, x29⟩ := a_closed3 k
  exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29⟩

def controlsK : PLift ((List.range 50).map b = [1, 6, 9, 17, 20, 24, 32, 37, 41, 48, 52, 52, 65, 69, 68, 82, 80, 85, 99, 96, 102, 110, 113, 117, 126, 130, 128, 147, 145, 142, 164, 154, 163, 181, 168, 178, 190, 191, 195, 206, 206, 200, 229, 223, 216, 246, 228, 239, 263, 244]) :=
  ⟨by decide +kernel⟩

/-- Controls: the entry's data a(0..49). -/
theorem controls : (List.range 50).map a =
    [1, 6, 9, 17, 20, 24, 32, 37, 41, 48, 52, 52, 65, 69, 68, 82, 80, 85, 99, 96, 102, 110, 113, 117, 126, 130, 128, 147, 145, 142, 164, 154, 163, 181, 168, 178, 190, 191, 195, 206, 206, 200, 229, 223, 216, 246, 228, 239, 263, 244] := by
  rw [show a = b from funext a_eq_b]
  exact controlsK.down

/-! The steps satisfy the recurrence, on one period of the residues (negative terms moved across). -/

def drec_baseK : PLift (∀ t : ℕ, t < 30 → dv (t + 20) + 2 * dv (t + 18) + 3 * dv (t + 16) + 3 * dv (t + 14) + 4 * dv (t + 12) + 4 * dv (t + 10) + 4 * dv (t + 8) + 3 * dv (t + 6) + 3 * dv (t + 4) + 2 * dv (t + 2) + dv (t + 0) = dv (t + 17) + 3 * dv (t + 15) + 5 * dv (t + 13) + 6 * dv (t + 11) + 6 * dv (t + 9) + 5 * dv (t + 7) + 3 * dv (t + 5) + dv (t + 3)) :=
  ⟨by decide +kernel⟩

theorem drec_base : ∀ t : ℕ, t < 30 → dv (t + 20) + 2 * dv (t + 18) + 3 * dv (t + 16) + 3 * dv (t + 14) + 4 * dv (t + 12) + 4 * dv (t + 10) + 4 * dv (t + 8) + 3 * dv (t + 6) + 3 * dv (t + 4) + 2 * dv (t + 2) + dv (t + 0) = dv (t + 17) + 3 * dv (t + 15) + 5 * dv (t + 13) + 6 * dv (t + 11) + 6 * dv (t + 9) + 5 * dv (t + 7) + 3 * dv (t + 5) + dv (t + 3) := drec_baseK.down

theorem drec (t : ℕ) : (dv (t + 20) : ℤ) = -2 * (dv (t + 18) : ℤ) + (dv (t + 17) : ℤ) - 3 * (dv (t + 16) : ℤ) + 3 * (dv (t + 15) : ℤ) - 3 * (dv (t + 14) : ℤ) + 5 * (dv (t + 13) : ℤ) - 4 * (dv (t + 12) : ℤ) + 6 * (dv (t + 11) : ℤ) - 4 * (dv (t + 10) : ℤ) + 6 * (dv (t + 9) : ℤ) - 4 * (dv (t + 8) : ℤ) + 5 * (dv (t + 7) : ℤ) - 3 * (dv (t + 6) : ℤ) + 3 * (dv (t + 5) : ℤ) - 3 * (dv (t + 4) : ℤ) + (dv (t + 3) : ℤ) - 2 * (dv (t + 2) : ℤ) - (dv (t + 0) : ℤ) := by
  have e : ∀ o : ℕ, dv (t + o) = dv (t % 30 + o) := fun o => by
    rw [dv, dv, Nat.mod_add_mod]
  rw [e 0, e 2, e 3, e 4, e 5, e 6, e 7, e 8, e 9, e 10, e 11, e 12, e 13, e 14, e 15, e 16, e 17, e 18, e 20]
  have h := congrArg (Nat.cast : ℕ → ℤ) (drec_base (t % 30) (Nat.mod_lt _ (by norm_num)))
  push_cast at h
  linarith

/-! The recurrence on its first 30 terms, by the kernel (negative terms moved across). -/

def recur_baseK : PLift (∀ q : ℕ, q < 30 → b (q + 21) + 2 * b (q + 19) + 3 * b (q + 17) + 3 * b (q + 15) + 4 * b (q + 13) + 4 * b (q + 11) + 4 * b (q + 9) + 3 * b (q + 7) + 3 * b (q + 5) + 2 * b (q + 3) + b (q + 1) = b (q + 18) + 3 * b (q + 16) + 5 * b (q + 14) + 6 * b (q + 12) + 6 * b (q + 10) + 5 * b (q + 8) + 3 * b (q + 6) + b (q + 4)) :=
  ⟨by decide +kernel⟩

theorem recur_base : ∀ q : ℕ, q < 30 → b (q + 21) + 2 * b (q + 19) + 3 * b (q + 17) + 3 * b (q + 15) + 4 * b (q + 13) + 4 * b (q + 11) + 4 * b (q + 9) + 3 * b (q + 7) + 3 * b (q + 5) + 2 * b (q + 3) + b (q + 1) = b (q + 18) + 3 * b (q + 16) + 5 * b (q + 14) + 6 * b (q + 12) + 6 * b (q + 10) + 5 * b (q + 8) + 3 * b (q + 6) + b (q + 4) := recur_baseK.down

theorem b_recur (q : ℕ) : (b (q + 21) : ℤ) = -2 * b (q + 19) + b (q + 18) - 3 * b (q + 17) + 3 * b (q + 16) - 3 * b (q + 15) + 5 * b (q + 14) - 4 * b (q + 13) + 6 * b (q + 12) - 4 * b (q + 11) + 6 * b (q + 10) - 4 * b (q + 9) + 5 * b (q + 8) - 3 * b (q + 7) + 3 * b (q + 6) - 3 * b (q + 5) + b (q + 4) - 2 * b (q + 3) - b (q + 1) := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rcases (show q < 30 ∨ 30 ≤ q by omega) with hq | hq
    · have h := congrArg (Nat.cast : ℕ → ℤ) (recur_base q hq)
      push_cast at h
      linarith
    · obtain ⟨v, rfl⟩ : ∃ v, q = v + 30 := ⟨q - 30, by omega⟩
      have h0 : (b (v + 21) : ℤ) = -2 * b (v + 19) + b (v + 18) - 3 * b (v + 17) + 3 * b (v + 16) - 3 * b (v + 15) + 5 * b (v + 14) - 4 * b (v + 13) + 6 * b (v + 12) - 4 * b (v + 11) + 6 * b (v + 10) - 4 * b (v + 9) + 5 * b (v + 8) - 3 * b (v + 7) + 3 * b (v + 6) - 3 * b (v + 5) + b (v + 4) - 2 * b (v + 3) - b (v + 1) := ih (v + 0) (by omega)
      have hd := drec v
      have s1 : (b (v + 31) : ℤ) = b (v + 1) + dv (v + 0) := by
        have h := b_step (v + 1) (le_trans (by decide : 1 ≤ 1) (Nat.le_add_left _ v))
        rw [show v + 1 + 30 = v + 31 from Nat.add_assoc _ _ _,
          show v + 1 - 1 = v + 0 from Nat.add_sub_assoc (by decide : 1 ≤ 1) v] at h
        exact_mod_cast h
      have s3 : (b (v + 33) : ℤ) = b (v + 3) + dv (v + 2) := by
        have h := b_step (v + 3) (le_trans (by decide : 1 ≤ 3) (Nat.le_add_left _ v))
        rw [show v + 3 + 30 = v + 33 from Nat.add_assoc _ _ _,
          show v + 3 - 1 = v + 2 from Nat.add_sub_assoc (by decide : 1 ≤ 3) v] at h
        exact_mod_cast h
      have s4 : (b (v + 34) : ℤ) = b (v + 4) + dv (v + 3) := by
        have h := b_step (v + 4) (le_trans (by decide : 1 ≤ 4) (Nat.le_add_left _ v))
        rw [show v + 4 + 30 = v + 34 from Nat.add_assoc _ _ _,
          show v + 4 - 1 = v + 3 from Nat.add_sub_assoc (by decide : 1 ≤ 4) v] at h
        exact_mod_cast h
      have s5 : (b (v + 35) : ℤ) = b (v + 5) + dv (v + 4) := by
        have h := b_step (v + 5) (le_trans (by decide : 1 ≤ 5) (Nat.le_add_left _ v))
        rw [show v + 5 + 30 = v + 35 from Nat.add_assoc _ _ _,
          show v + 5 - 1 = v + 4 from Nat.add_sub_assoc (by decide : 1 ≤ 5) v] at h
        exact_mod_cast h
      have s6 : (b (v + 36) : ℤ) = b (v + 6) + dv (v + 5) := by
        have h := b_step (v + 6) (le_trans (by decide : 1 ≤ 6) (Nat.le_add_left _ v))
        rw [show v + 6 + 30 = v + 36 from Nat.add_assoc _ _ _,
          show v + 6 - 1 = v + 5 from Nat.add_sub_assoc (by decide : 1 ≤ 6) v] at h
        exact_mod_cast h
      have s7 : (b (v + 37) : ℤ) = b (v + 7) + dv (v + 6) := by
        have h := b_step (v + 7) (le_trans (by decide : 1 ≤ 7) (Nat.le_add_left _ v))
        rw [show v + 7 + 30 = v + 37 from Nat.add_assoc _ _ _,
          show v + 7 - 1 = v + 6 from Nat.add_sub_assoc (by decide : 1 ≤ 7) v] at h
        exact_mod_cast h
      have s8 : (b (v + 38) : ℤ) = b (v + 8) + dv (v + 7) := by
        have h := b_step (v + 8) (le_trans (by decide : 1 ≤ 8) (Nat.le_add_left _ v))
        rw [show v + 8 + 30 = v + 38 from Nat.add_assoc _ _ _,
          show v + 8 - 1 = v + 7 from Nat.add_sub_assoc (by decide : 1 ≤ 8) v] at h
        exact_mod_cast h
      have s9 : (b (v + 39) : ℤ) = b (v + 9) + dv (v + 8) := by
        have h := b_step (v + 9) (le_trans (by decide : 1 ≤ 9) (Nat.le_add_left _ v))
        rw [show v + 9 + 30 = v + 39 from Nat.add_assoc _ _ _,
          show v + 9 - 1 = v + 8 from Nat.add_sub_assoc (by decide : 1 ≤ 9) v] at h
        exact_mod_cast h
      have s10 : (b (v + 40) : ℤ) = b (v + 10) + dv (v + 9) := by
        have h := b_step (v + 10) (le_trans (by decide : 1 ≤ 10) (Nat.le_add_left _ v))
        rw [show v + 10 + 30 = v + 40 from Nat.add_assoc _ _ _,
          show v + 10 - 1 = v + 9 from Nat.add_sub_assoc (by decide : 1 ≤ 10) v] at h
        exact_mod_cast h
      have s11 : (b (v + 41) : ℤ) = b (v + 11) + dv (v + 10) := by
        have h := b_step (v + 11) (le_trans (by decide : 1 ≤ 11) (Nat.le_add_left _ v))
        rw [show v + 11 + 30 = v + 41 from Nat.add_assoc _ _ _,
          show v + 11 - 1 = v + 10 from Nat.add_sub_assoc (by decide : 1 ≤ 11) v] at h
        exact_mod_cast h
      have s12 : (b (v + 42) : ℤ) = b (v + 12) + dv (v + 11) := by
        have h := b_step (v + 12) (le_trans (by decide : 1 ≤ 12) (Nat.le_add_left _ v))
        rw [show v + 12 + 30 = v + 42 from Nat.add_assoc _ _ _,
          show v + 12 - 1 = v + 11 from Nat.add_sub_assoc (by decide : 1 ≤ 12) v] at h
        exact_mod_cast h
      have s13 : (b (v + 43) : ℤ) = b (v + 13) + dv (v + 12) := by
        have h := b_step (v + 13) (le_trans (by decide : 1 ≤ 13) (Nat.le_add_left _ v))
        rw [show v + 13 + 30 = v + 43 from Nat.add_assoc _ _ _,
          show v + 13 - 1 = v + 12 from Nat.add_sub_assoc (by decide : 1 ≤ 13) v] at h
        exact_mod_cast h
      have s14 : (b (v + 44) : ℤ) = b (v + 14) + dv (v + 13) := by
        have h := b_step (v + 14) (le_trans (by decide : 1 ≤ 14) (Nat.le_add_left _ v))
        rw [show v + 14 + 30 = v + 44 from Nat.add_assoc _ _ _,
          show v + 14 - 1 = v + 13 from Nat.add_sub_assoc (by decide : 1 ≤ 14) v] at h
        exact_mod_cast h
      have s15 : (b (v + 45) : ℤ) = b (v + 15) + dv (v + 14) := by
        have h := b_step (v + 15) (le_trans (by decide : 1 ≤ 15) (Nat.le_add_left _ v))
        rw [show v + 15 + 30 = v + 45 from Nat.add_assoc _ _ _,
          show v + 15 - 1 = v + 14 from Nat.add_sub_assoc (by decide : 1 ≤ 15) v] at h
        exact_mod_cast h
      have s16 : (b (v + 46) : ℤ) = b (v + 16) + dv (v + 15) := by
        have h := b_step (v + 16) (le_trans (by decide : 1 ≤ 16) (Nat.le_add_left _ v))
        rw [show v + 16 + 30 = v + 46 from Nat.add_assoc _ _ _,
          show v + 16 - 1 = v + 15 from Nat.add_sub_assoc (by decide : 1 ≤ 16) v] at h
        exact_mod_cast h
      have s17 : (b (v + 47) : ℤ) = b (v + 17) + dv (v + 16) := by
        have h := b_step (v + 17) (le_trans (by decide : 1 ≤ 17) (Nat.le_add_left _ v))
        rw [show v + 17 + 30 = v + 47 from Nat.add_assoc _ _ _,
          show v + 17 - 1 = v + 16 from Nat.add_sub_assoc (by decide : 1 ≤ 17) v] at h
        exact_mod_cast h
      have s18 : (b (v + 48) : ℤ) = b (v + 18) + dv (v + 17) := by
        have h := b_step (v + 18) (le_trans (by decide : 1 ≤ 18) (Nat.le_add_left _ v))
        rw [show v + 18 + 30 = v + 48 from Nat.add_assoc _ _ _,
          show v + 18 - 1 = v + 17 from Nat.add_sub_assoc (by decide : 1 ≤ 18) v] at h
        exact_mod_cast h
      have s19 : (b (v + 49) : ℤ) = b (v + 19) + dv (v + 18) := by
        have h := b_step (v + 19) (le_trans (by decide : 1 ≤ 19) (Nat.le_add_left _ v))
        rw [show v + 19 + 30 = v + 49 from Nat.add_assoc _ _ _,
          show v + 19 - 1 = v + 18 from Nat.add_sub_assoc (by decide : 1 ≤ 19) v] at h
        exact_mod_cast h
      have s21 : (b (v + 51) : ℤ) = b (v + 21) + dv (v + 20) := by
        have h := b_step (v + 21) (le_trans (by decide : 1 ≤ 21) (Nat.le_add_left _ v))
        rw [show v + 21 + 30 = v + 51 from Nat.add_assoc _ _ _,
          show v + 21 - 1 = v + 20 from Nat.add_sub_assoc (by decide : 1 ≤ 21) v] at h
        exact_mod_cast h
      show (b (v + 51) : ℤ) = -2 * b (v + 49) + b (v + 48) - 3 * b (v + 47) + 3 * b (v + 46) - 3 * b (v + 45) + 5 * b (v + 44) - 4 * b (v + 43) + 6 * b (v + 42) - 4 * b (v + 41) + 6 * b (v + 40) - 4 * b (v + 39) + 5 * b (v + 38) - 3 * b (v + 37) + 3 * b (v + 36) - 3 * b (v + 35) + b (v + 34) - 2 * b (v + 33) - b (v + 31)
      linear_combination s21 - (-2) * s19 - (1) * s18 - (-3) * s17 - (3) * s16 - (-3) * s15 - (5) * s14 - (-4) * s13 - (6) * s12 - (-4) * s11 - (6) * s10 - (-4) * s9 - (5) * s8 - (-3) * s7 - (3) * s6 - (-3) * s5 - (1) * s4 - (-2) * s3 - (-1) * s1 + h0 + hd

/-- The recurrence. -/
theorem recur : ∀ n : ℕ, 20 < n → (a n : ℤ) = -2 * a (n - 2) + a (n - 3) - 3 * a (n - 4) + 3 * a (n - 5) - 3 * a (n - 6) + 5 * a (n - 7) - 4 * a (n - 8) + 6 * a (n - 9) - 4 * a (n - 10) + 6 * a (n - 11) - 4 * a (n - 12) + 5 * a (n - 13) - 3 * a (n - 14) + 3 * a (n - 15) - 3 * a (n - 16) + a (n - 17) - 2 * a (n - 18) - a (n - 20) := by
  intro n hn
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 21 := ⟨n - 21, by omega⟩
  rw [show q + 21 - 2 = q + 19 from Nat.add_sub_assoc (by decide : 2 ≤ 21) q, show q + 21 - 3 = q + 18 from Nat.add_sub_assoc (by decide : 3 ≤ 21) q, show q + 21 - 4 = q + 17 from Nat.add_sub_assoc (by decide : 4 ≤ 21) q, show q + 21 - 5 = q + 16 from Nat.add_sub_assoc (by decide : 5 ≤ 21) q, show q + 21 - 6 = q + 15 from Nat.add_sub_assoc (by decide : 6 ≤ 21) q, show q + 21 - 7 = q + 14 from Nat.add_sub_assoc (by decide : 7 ≤ 21) q, show q + 21 - 8 = q + 13 from Nat.add_sub_assoc (by decide : 8 ≤ 21) q, show q + 21 - 9 = q + 12 from Nat.add_sub_assoc (by decide : 9 ≤ 21) q, show q + 21 - 10 = q + 11 from Nat.add_sub_assoc (by decide : 10 ≤ 21) q, show q + 21 - 11 = q + 10 from Nat.add_sub_assoc (by decide : 11 ≤ 21) q, show q + 21 - 12 = q + 9 from Nat.add_sub_assoc (by decide : 12 ≤ 21) q, show q + 21 - 13 = q + 8 from Nat.add_sub_assoc (by decide : 13 ≤ 21) q, show q + 21 - 14 = q + 7 from Nat.add_sub_assoc (by decide : 14 ≤ 21) q, show q + 21 - 15 = q + 6 from Nat.add_sub_assoc (by decide : 15 ≤ 21) q, show q + 21 - 16 = q + 5 from Nat.add_sub_assoc (by decide : 16 ≤ 21) q, show q + 21 - 17 = q + 4 from Nat.add_sub_assoc (by decide : 17 ≤ 21) q, show q + 21 - 18 = q + 3 from Nat.add_sub_assoc (by decide : 18 ≤ 21) q, show q + 21 - 20 = q + 1 from Nat.add_sub_assoc (by decide : 20 ≤ 21) q]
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

/-- The coefficients of A * DEN and NUM agree below 21, in natural numbers (negative terms moved
across). -/
def gfL (n : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (b n) (Nat.mul 2 (bk n 2))) (Nat.mul 3 (bk n 4))) (Nat.mul 3 (bk n 6))) (Nat.mul 4 (bk n 8))) (Nat.mul 4 (bk n 10))) (Nat.mul 4 (bk n 12))) (Nat.mul 3 (bk n 14))) (Nat.mul 3 (bk n 16))) (Nat.mul 2 (bk n 18))) (bk n 20)

def gfR (n : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (bk n 3) (Nat.mul 3 (bk n 5))) (Nat.mul 5 (bk n 7))) (Nat.mul 6 (bk n 9))) (Nat.mul 6 (bk n 11))) (Nat.mul 5 (bk n 13))) (Nat.mul 3 (bk n 15))) (bk n 17)) (ind n 0)) (Nat.mul 6 (ind n 1))) (Nat.mul 11 (ind n 2))) (Nat.mul 28 (ind n 3))) (Nat.mul 35 (ind n 4))) (Nat.mul 64 (ind n 5))) (Nat.mul 67 (ind n 6))) (Nat.mul 102 (ind n 7))) (Nat.mul 91 (ind n 8))) (Nat.mul 126 (ind n 9))) (Nat.mul 100 (ind n 10))) (Nat.mul 126 (ind n 11))) (Nat.mul 91 (ind n 12))) (Nat.mul 102 (ind n 13))) (Nat.mul 67 (ind n 14))) (Nat.mul 64 (ind n 15))) (Nat.mul 35 (ind n 16))) (Nat.mul 28 (ind n 17))) (Nat.mul 11 (ind n 18))) (Nat.mul 6 (ind n 19))) (ind n 20)

def gfK : PLift ((allR 21 fun n => Nat.beq (gfL n) (gfR n)) = true) :=
  ⟨by decide +kernel⟩

/-- The coefficient identity of the g.f. below 21, from the kernel check. -/
theorem gf_low (n : ℕ) (hn : n < 21) :
    1 * (b (n) : ℚ) + 2 * (if 2 ≤ n then (b (n - 2) : ℚ) else 0) - 1 * (if 3 ≤ n then (b (n - 3) : ℚ) else 0) + 3 * (if 4 ≤ n then (b (n - 4) : ℚ) else 0) - 3 * (if 5 ≤ n then (b (n - 5) : ℚ) else 0) + 3 * (if 6 ≤ n then (b (n - 6) : ℚ) else 0) - 5 * (if 7 ≤ n then (b (n - 7) : ℚ) else 0) + 4 * (if 8 ≤ n then (b (n - 8) : ℚ) else 0) - 6 * (if 9 ≤ n then (b (n - 9) : ℚ) else 0) + 4 * (if 10 ≤ n then (b (n - 10) : ℚ) else 0) - 6 * (if 11 ≤ n then (b (n - 11) : ℚ) else 0) + 4 * (if 12 ≤ n then (b (n - 12) : ℚ) else 0) - 5 * (if 13 ≤ n then (b (n - 13) : ℚ) else 0) + 3 * (if 14 ≤ n then (b (n - 14) : ℚ) else 0) - 3 * (if 15 ≤ n then (b (n - 15) : ℚ) else 0) + 3 * (if 16 ≤ n then (b (n - 16) : ℚ) else 0) - 1 * (if 17 ≤ n then (b (n - 17) : ℚ) else 0) + 2 * (if 18 ≤ n then (b (n - 18) : ℚ) else 0) + 1 * (if 20 ≤ n then (b (n - 20) : ℚ) else 0) =
      (if n = 0 then (1 : ℚ) else 0) * 1 + (if n = 1 then (1 : ℚ) else 0) * 6 + (if n = 2 then (1 : ℚ) else 0) * 11 + (if n = 3 then (1 : ℚ) else 0) * 28 + (if n = 4 then (1 : ℚ) else 0) * 35 + (if n = 5 then (1 : ℚ) else 0) * 64 + (if n = 6 then (1 : ℚ) else 0) * 67 + (if n = 7 then (1 : ℚ) else 0) * 102 + (if n = 8 then (1 : ℚ) else 0) * 91 + (if n = 9 then (1 : ℚ) else 0) * 126 + (if n = 10 then (1 : ℚ) else 0) * 100 + (if n = 11 then (1 : ℚ) else 0) * 126 + (if n = 12 then (1 : ℚ) else 0) * 91 + (if n = 13 then (1 : ℚ) else 0) * 102 + (if n = 14 then (1 : ℚ) else 0) * 67 + (if n = 15 then (1 : ℚ) else 0) * 64 + (if n = 16 then (1 : ℚ) else 0) * 35 + (if n = 17 then (1 : ℚ) else 0) * 28 + (if n = 18 then (1 : ℚ) else 0) * 11 + (if n = 19 then (1 : ℚ) else 0) * 6 + (if n = 20 then (1 : ℚ) else 0) * 1 := by
  have h := (allR_iff _ _).1 gfK.down n hn
  rw [Nat.beq_eq] at h
  have hq := congrArg (Nat.cast : ℕ → ℚ) h
  simp only [gfL, gfR, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    Nat.cast_zero, cast_bk, cast_ind] at hq
  linarith

/-- The coefficient identity of the g.f. from 21 on, from the recurrence. -/
theorem gf_high (q : ℕ) :
    1 * (b (q + 21) : ℚ) + 2 * (if 2 ≤ q + 21 then (b (q + 21 - 2) : ℚ) else 0) - 1 * (if 3 ≤ q + 21 then (b (q + 21 - 3) : ℚ) else 0) + 3 * (if 4 ≤ q + 21 then (b (q + 21 - 4) : ℚ) else 0) - 3 * (if 5 ≤ q + 21 then (b (q + 21 - 5) : ℚ) else 0) + 3 * (if 6 ≤ q + 21 then (b (q + 21 - 6) : ℚ) else 0) - 5 * (if 7 ≤ q + 21 then (b (q + 21 - 7) : ℚ) else 0) + 4 * (if 8 ≤ q + 21 then (b (q + 21 - 8) : ℚ) else 0) - 6 * (if 9 ≤ q + 21 then (b (q + 21 - 9) : ℚ) else 0) + 4 * (if 10 ≤ q + 21 then (b (q + 21 - 10) : ℚ) else 0) - 6 * (if 11 ≤ q + 21 then (b (q + 21 - 11) : ℚ) else 0) + 4 * (if 12 ≤ q + 21 then (b (q + 21 - 12) : ℚ) else 0) - 5 * (if 13 ≤ q + 21 then (b (q + 21 - 13) : ℚ) else 0) + 3 * (if 14 ≤ q + 21 then (b (q + 21 - 14) : ℚ) else 0) - 3 * (if 15 ≤ q + 21 then (b (q + 21 - 15) : ℚ) else 0) + 3 * (if 16 ≤ q + 21 then (b (q + 21 - 16) : ℚ) else 0) - 1 * (if 17 ≤ q + 21 then (b (q + 21 - 17) : ℚ) else 0) + 2 * (if 18 ≤ q + 21 then (b (q + 21 - 18) : ℚ) else 0) + 1 * (if 20 ≤ q + 21 then (b (q + 21 - 20) : ℚ) else 0) =
      (if q + 21 = 0 then (1 : ℚ) else 0) * 1 + (if q + 21 = 1 then (1 : ℚ) else 0) * 6 + (if q + 21 = 2 then (1 : ℚ) else 0) * 11 + (if q + 21 = 3 then (1 : ℚ) else 0) * 28 + (if q + 21 = 4 then (1 : ℚ) else 0) * 35 + (if q + 21 = 5 then (1 : ℚ) else 0) * 64 + (if q + 21 = 6 then (1 : ℚ) else 0) * 67 + (if q + 21 = 7 then (1 : ℚ) else 0) * 102 + (if q + 21 = 8 then (1 : ℚ) else 0) * 91 + (if q + 21 = 9 then (1 : ℚ) else 0) * 126 + (if q + 21 = 10 then (1 : ℚ) else 0) * 100 + (if q + 21 = 11 then (1 : ℚ) else 0) * 126 + (if q + 21 = 12 then (1 : ℚ) else 0) * 91 + (if q + 21 = 13 then (1 : ℚ) else 0) * 102 + (if q + 21 = 14 then (1 : ℚ) else 0) * 67 + (if q + 21 = 15 then (1 : ℚ) else 0) * 64 + (if q + 21 = 16 then (1 : ℚ) else 0) * 35 + (if q + 21 = 17 then (1 : ℚ) else 0) * 28 + (if q + 21 = 18 then (1 : ℚ) else 0) * 11 + (if q + 21 = 19 then (1 : ℚ) else 0) * 6 + (if q + 21 = 20 then (1 : ℚ) else 0) * 1 := by
  have h : (b (q + 21) : ℤ) = -2 * b (q + 19) + b (q + 18) - 3 * b (q + 17) + 3 * b (q + 16) - 3 * b (q + 15) + 5 * b (q + 14) - 4 * b (q + 13) + 6 * b (q + 12) - 4 * b (q + 11) + 6 * b (q + 10) - 4 * b (q + 9) + 5 * b (q + 8) - 3 * b (q + 7) + 3 * b (q + 6) - 3 * b (q + 5) + b (q + 4) - 2 * b (q + 3) - b (q + 1) := b_recur (q + 0)
  have hq := congrArg (fun z : ℤ => (z : ℚ)) h
  push_cast at hq
  simp only [show q + 21 - 2 = q + 19 from Nat.add_sub_assoc (by decide : 2 ≤ 21) q, show q + 21 - 3 = q + 18 from Nat.add_sub_assoc (by decide : 3 ≤ 21) q, show q + 21 - 4 = q + 17 from Nat.add_sub_assoc (by decide : 4 ≤ 21) q, show q + 21 - 5 = q + 16 from Nat.add_sub_assoc (by decide : 5 ≤ 21) q, show q + 21 - 6 = q + 15 from Nat.add_sub_assoc (by decide : 6 ≤ 21) q, show q + 21 - 7 = q + 14 from Nat.add_sub_assoc (by decide : 7 ≤ 21) q, show q + 21 - 8 = q + 13 from Nat.add_sub_assoc (by decide : 8 ≤ 21) q, show q + 21 - 9 = q + 12 from Nat.add_sub_assoc (by decide : 9 ≤ 21) q, show q + 21 - 10 = q + 11 from Nat.add_sub_assoc (by decide : 10 ≤ 21) q, show q + 21 - 11 = q + 10 from Nat.add_sub_assoc (by decide : 11 ≤ 21) q, show q + 21 - 12 = q + 9 from Nat.add_sub_assoc (by decide : 12 ≤ 21) q, show q + 21 - 13 = q + 8 from Nat.add_sub_assoc (by decide : 13 ≤ 21) q, show q + 21 - 14 = q + 7 from Nat.add_sub_assoc (by decide : 14 ≤ 21) q, show q + 21 - 15 = q + 6 from Nat.add_sub_assoc (by decide : 15 ≤ 21) q, show q + 21 - 16 = q + 5 from Nat.add_sub_assoc (by decide : 16 ≤ 21) q, show q + 21 - 17 = q + 4 from Nat.add_sub_assoc (by decide : 17 ≤ 21) q, show q + 21 - 18 = q + 3 from Nat.add_sub_assoc (by decide : 18 ≤ 21) q, show q + 21 - 20 = q + 1 from Nat.add_sub_assoc (by decide : 20 ≤ 21) q, show 2 ≤ q + 21 from le_trans (by decide : 2 ≤ 21) (Nat.le_add_left 21 q), show 3 ≤ q + 21 from le_trans (by decide : 3 ≤ 21) (Nat.le_add_left 21 q), show 4 ≤ q + 21 from le_trans (by decide : 4 ≤ 21) (Nat.le_add_left 21 q), show 5 ≤ q + 21 from le_trans (by decide : 5 ≤ 21) (Nat.le_add_left 21 q), show 6 ≤ q + 21 from le_trans (by decide : 6 ≤ 21) (Nat.le_add_left 21 q), show 7 ≤ q + 21 from le_trans (by decide : 7 ≤ 21) (Nat.le_add_left 21 q), show 8 ≤ q + 21 from le_trans (by decide : 8 ≤ 21) (Nat.le_add_left 21 q), show 9 ≤ q + 21 from le_trans (by decide : 9 ≤ 21) (Nat.le_add_left 21 q), show 10 ≤ q + 21 from le_trans (by decide : 10 ≤ 21) (Nat.le_add_left 21 q), show 11 ≤ q + 21 from le_trans (by decide : 11 ≤ 21) (Nat.le_add_left 21 q), show 12 ≤ q + 21 from le_trans (by decide : 12 ≤ 21) (Nat.le_add_left 21 q), show 13 ≤ q + 21 from le_trans (by decide : 13 ≤ 21) (Nat.le_add_left 21 q), show 14 ≤ q + 21 from le_trans (by decide : 14 ≤ 21) (Nat.le_add_left 21 q), show 15 ≤ q + 21 from le_trans (by decide : 15 ≤ 21) (Nat.le_add_left 21 q), show 16 ≤ q + 21 from le_trans (by decide : 16 ≤ 21) (Nat.le_add_left 21 q), show 17 ≤ q + 21 from le_trans (by decide : 17 ≤ 21) (Nat.le_add_left 21 q), show 18 ≤ q + 21 from le_trans (by decide : 18 ≤ 21) (Nat.le_add_left 21 q), show 20 ≤ q + 21 from le_trans (by decide : 20 ≤ 21) (Nat.le_add_left 21 q), show ¬ q + 21 = 0 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 21) (Nat.le_add_left 21 q)), show ¬ q + 21 = 1 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 1 < 21) (Nat.le_add_left 21 q)), show ¬ q + 21 = 2 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 2 < 21) (Nat.le_add_left 21 q)), show ¬ q + 21 = 3 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 3 < 21) (Nat.le_add_left 21 q)), show ¬ q + 21 = 4 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 4 < 21) (Nat.le_add_left 21 q)), show ¬ q + 21 = 5 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 5 < 21) (Nat.le_add_left 21 q)), show ¬ q + 21 = 6 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 6 < 21) (Nat.le_add_left 21 q)), show ¬ q + 21 = 7 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 7 < 21) (Nat.le_add_left 21 q)), show ¬ q + 21 = 8 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 8 < 21) (Nat.le_add_left 21 q)), show ¬ q + 21 = 9 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 9 < 21) (Nat.le_add_left 21 q)), show ¬ q + 21 = 10 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 10 < 21) (Nat.le_add_left 21 q)), show ¬ q + 21 = 11 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 11 < 21) (Nat.le_add_left 21 q)), show ¬ q + 21 = 12 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 12 < 21) (Nat.le_add_left 21 q)), show ¬ q + 21 = 13 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 13 < 21) (Nat.le_add_left 21 q)), show ¬ q + 21 = 14 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 14 < 21) (Nat.le_add_left 21 q)), show ¬ q + 21 = 15 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 15 < 21) (Nat.le_add_left 21 q)), show ¬ q + 21 = 16 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 16 < 21) (Nat.le_add_left 21 q)), show ¬ q + 21 = 17 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 17 < 21) (Nat.le_add_left 21 q)), show ¬ q + 21 = 18 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 18 < 21) (Nat.le_add_left 21 q)), show ¬ q + 21 = 19 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 19 < 21) (Nat.le_add_left 21 q)), show ¬ q + 21 = 20 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 20 < 21) (Nat.le_add_left 21 q)), if_true, if_false]
  linear_combination (1) * hq

open PowerSeries in
/-- The denominator times A, as a sum of monomials. -/
theorem gf_den (A : ℚ⟦X⟧) : A * ((X - 1) ^ 2 * (X ^ 2 - X + 1) * (X ^ 2 + X + 1) ^ 2 * (X ^ 4 - X ^ 3 + X ^ 2 - X + 1) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) ^ 2) = C 1 * A + C 2 * (A * X ^ 2) - C 1 * (A * X ^ 3) + C 3 * (A * X ^ 4) - C 3 * (A * X ^ 5) + C 3 * (A * X ^ 6) - C 5 * (A * X ^ 7) + C 4 * (A * X ^ 8) - C 6 * (A * X ^ 9) + C 4 * (A * X ^ 10) - C 6 * (A * X ^ 11) + C 4 * (A * X ^ 12) - C 5 * (A * X ^ 13) + C 3 * (A * X ^ 14) - C 3 * (A * X ^ 15) + C 3 * (A * X ^ 16) - C 1 * (A * X ^ 17) + C 2 * (A * X ^ 18) + C 1 * (A * X ^ 20) := by
  simp only [map_ofNat, map_one]
  ring

open PowerSeries in
/-- The numerator as a sum of monomials. -/
theorem gf_num : (X ^ 20 + 6 * X ^ 19 + 11 * X ^ 18 + 28 * X ^ 17 + 35 * X ^ 16 + 64 * X ^ 15 + 67 * X ^ 14 + 102 * X ^ 13 + 91 * X ^ 12 + 126 * X ^ 11 + 100 * X ^ 10 + 126 * X ^ 9 + 91 * X ^ 8 + 102 * X ^ 7 + 67 * X ^ 6 + 64 * X ^ 5 + 35 * X ^ 4 + 28 * X ^ 3 + 11 * X ^ 2 + 6 * X + 1 : ℚ⟦X⟧) = X ^ 0 * C 1 + X ^ 1 * C 6 + X ^ 2 * C 11 + X ^ 3 * C 28 + X ^ 4 * C 35 + X ^ 5 * C 64 + X ^ 6 * C 67 + X ^ 7 * C 102 + X ^ 8 * C 91 + X ^ 9 * C 126 + X ^ 10 * C 100 + X ^ 11 * C 126 + X ^ 12 * C 91 + X ^ 13 * C 102 + X ^ 14 * C 67 + X ^ 15 * C 64 + X ^ 16 * C 35 + X ^ 17 * C 28 + X ^ 18 * C 11 + X ^ 19 * C 6 + X ^ 20 * C 1 := by
  simp only [map_ofNat, map_one]
  ring

open PowerSeries in
/-- The generating function. -/
theorem gf : PowerSeries.mk (fun n => (a n : ℚ)) * ((X - 1) ^ 2 * (X ^ 2 - X + 1) * (X ^ 2 + X + 1) ^ 2 * (X ^ 4 - X ^ 3 + X ^ 2 - X + 1) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) ^ 2) =
      X ^ 20 + 6 * X ^ 19 + 11 * X ^ 18 + 28 * X ^ 17 + 35 * X ^ 16 + 64 * X ^ 15 + 67 * X ^ 14 + 102 * X ^ 13 + 91 * X ^ 12 + 126 * X ^ 11 + 100 * X ^ 10 + 126 * X ^ 9 + 91 * X ^ 8 + 102 * X ^ 7 + 67 * X ^ 6 + 64 * X ^ 5 + 35 * X ^ 4 + 28 * X ^ 3 + 11 * X ^ 2 + 6 * X + 1 := by
  set A : ℚ⟦X⟧ := PowerSeries.mk (fun n => (a n : ℚ)) with hA
  rw [gf_den A, gf_num]
  ext n
  have hc : ∀ k, coeff k A = (b k : ℚ) := fun k => by rw [hA, coeff_mk, a_eq_b]
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_C, coeff_X_pow, coeff_mul_X_pow', hc]
  rcases Nat.lt_or_ge n 21 with hn | hn
  · linarith [gf_low n hn]
  · obtain ⟨q, rfl⟩ : ∃ q, n = q + 21 := ⟨n - 21, by omega⟩
    linarith [gf_high q]

end Count

open PowerSeries in
/-- The generating function. -/
theorem gf : PowerSeries.mk (fun n => (a n : ℚ)) * ((X - 1) ^ 2 * (X ^ 2 - X + 1) * (X ^ 2 + X + 1) ^ 2 * (X ^ 4 - X ^ 3 + X ^ 2 - X + 1) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) ^ 2) =
      X ^ 20 + 6 * X ^ 19 + 11 * X ^ 18 + 28 * X ^ 17 + 35 * X ^ 16 + 64 * X ^ 15 + 67 * X ^ 14 + 102 * X ^ 13 + 91 * X ^ 12 + 126 * X ^ 11 + 100 * X ^ 10 + 126 * X ^ 9 + 91 * X ^ 8 + 102 * X ^ 7 + 67 * X ^ 6 + 64 * X ^ 5 + 35 * X ^ 4 + 28 * X ^ 3 + 11 * X ^ 2 + 6 * X + 1 := Count.gf

/-- The recurrence. -/
theorem recur : ∀ n : ℕ, 20 < n → (a n : ℤ) = -2 * a (n - 2) + a (n - 3) - 3 * a (n - 4) + 3 * a (n - 5) - 3 * a (n - 6) + 5 * a (n - 7) - 4 * a (n - 8) + 6 * a (n - 9) - 4 * a (n - 10) + 6 * a (n - 11) - 4 * a (n - 12) + 5 * a (n - 13) - 3 * a (n - 14) + 3 * a (n - 15) - 3 * a (n - 16) + a (n - 17) - 2 * a (n - 18) - a (n - 20) := Count.recur

/-- Controls: the entry's data a(0..49). -/
theorem controls : (List.range 50).map a =
    [1, 6, 9, 17, 20, 24, 32, 37, 41, 48, 52, 52, 65, 69, 68, 82, 80, 85, 99, 96, 102, 110, 113, 117, 126, 130, 128, 147, 145, 142, 164, 154, 163, 181, 168, 178, 190, 191, 195, 206, 206, 200, 229, 223, 216, 246, 228, 239, 263, 244] := Count.controls

/-- The step a(n + 30) = a(n) + Count.dv (n - 1) for n ≥ 1. -/
theorem a_step (n : ℕ) (hn : 1 ≤ n) : a (n + 30) = a n + Count.dv (n - 1) := Count.a_step n hn

/-- The closed form per residue of n mod 30, for n ≥ 1. -/
theorem a_closed (k : ℕ) :
    a (30 * k + 1) = 148 * k + 6 ∧
    a (30 * k + 2) = 154 * k + 9 ∧
    a (30 * k + 3) = 164 * k + 17 ∧
    a (30 * k + 4) = 148 * k + 20 ∧
    a (30 * k + 5) = 154 * k + 24 ∧
    a (30 * k + 6) = 158 * k + 32 ∧
    a (30 * k + 7) = 154 * k + 37 ∧
    a (30 * k + 8) = 154 * k + 41 ∧
    a (30 * k + 9) = 158 * k + 48 ∧
    a (30 * k + 10) = 154 * k + 52 ∧
    a (30 * k + 11) = 148 * k + 52 ∧
    a (30 * k + 12) = 164 * k + 65 ∧
    a (30 * k + 13) = 154 * k + 69 ∧
    a (30 * k + 14) = 148 * k + 68 ∧
    a (30 * k + 15) = 164 * k + 82 ∧
    a (30 * k + 16) = 148 * k + 80 ∧
    a (30 * k + 17) = 154 * k + 85 ∧
    a (30 * k + 18) = 164 * k + 99 ∧
    a (30 * k + 19) = 148 * k + 96 ∧
    a (30 * k + 20) = 154 * k + 102 ∧
    a (30 * k + 21) = 158 * k + 110 ∧
    a (30 * k + 22) = 154 * k + 113 ∧
    a (30 * k + 23) = 154 * k + 117 ∧
    a (30 * k + 24) = 158 * k + 126 ∧
    a (30 * k + 25) = 154 * k + 130 ∧
    a (30 * k + 26) = 148 * k + 128 ∧
    a (30 * k + 27) = 164 * k + 147 ∧
    a (30 * k + 28) = 154 * k + 145 ∧
    a (30 * k + 29) = 148 * k + 142 ∧
    a (30 * k + 30) = 164 * k + 164 := Count.a_closed k

open PowerSeries in
/-- main of the statement, word for word. -/
theorem conjecture :
    PowerSeries.mk (fun n => (a n : ℚ)) * ((X - 1) ^ 2 * (X ^ 2 - X + 1) * (X ^ 2 + X + 1) ^ 2 * (X ^ 4 - X ^ 3 + X ^ 2 - X + 1) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) ^ 2) =
      X ^ 20 + 6 * X ^ 19 + 11 * X ^ 18 + 28 * X ^ 17 + 35 * X ^ 16 + 64 * X ^ 15 + 67 * X ^ 14 + 102 * X ^ 13 + 91 * X ^ 12 + 126 * X ^ 11 + 100 * X ^ 10 + 126 * X ^ 9 + 91 * X ^ 8 + 102 * X ^ 7 + 67 * X ^ 6 + 64 * X ^ 5 + 35 * X ^ 4 + 28 * X ^ 3 + 11 * X ^ 2 + 6 * X + 1 ∧
    ∀ n : ℕ, 20 < n → (a n : ℤ) = -2 * a (n - 2) + a (n - 3) - 3 * a (n - 4) + 3 * a (n - 5) - 3 * a (n - 6) + 5 * a (n - 7) - 4 * a (n - 8) + 6 * a (n - 9) - 4 * a (n - 10) + 6 * a (n - 11) - 4 * a (n - 12) + 5 * a (n - 13) - 3 * a (n - 14) + 3 * a (n - 15) - 3 * a (n - 16) + a (n - 17) - 2 * a (n - 18) - a (n - 20) :=
  ⟨gf, recur⟩

end OMA.S_oeis_a316068

theorem OMA.solution : type_of% @OMA.S_oeis_a316068.main :=
  OMA.S_oeis_a316068.conjecture
