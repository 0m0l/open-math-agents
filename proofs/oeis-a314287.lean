import OMAStatements.S_oeis_a314287

namespace OMA.S_oeis_a314287






/-- The vertex of class s in the cell (x, y) of the translation lattice is (x, y, s). -/
abbrev V := ℤ × ℤ × Fin 15

/-- Field k of the B-bit fields packed in the natural number T. -/
def tgetN (T B k : ℕ) : ℕ := T >>> (B * k) % 2 ^ B

/-- Field k of the B-bit fields packed in the natural number T, each stored as value + off. -/
def tget (T B off k : ℕ) : ℤ := (tgetN T B k : ℤ) - (off : ℤ)

def CcT (s : ℕ) : ℕ :=
  match s with
  | 0 => 168811398924441
  | 1 => 150119987579016
  | 2 => 170130792666471
  | 3 => 188822204011896
  | 4 => 168884698576776
  | 5 => 151439381321046
  | 6 => 131428576233591
  | 7 => 170057493014136
  | 8 => 133851776504901
  | 9 => 150193287231351
  | 10 => 113840971417446
  | 11 => 113914271069781
  | 12 => 151366081668711
  | 13 => 132678982067541
  | 14 => 132605682415206
  | _ => 0

/-- The potential of facet i is Ac i * x + Bc i * y + Cc s i at (x, y, s) (packed tables, which
the kernel reads in constant time). -/
def Ac (i : Fin 12) : ℤ := tget 76389160818516 4 8 i.val

def Bc (i : Fin 12) : ℤ := tget 171303587103831 4 8 i.val

def Cc (s : Fin 15) (i : Fin 12) : ℤ := tget (CcT s.val) 4 8 i.val

/-- The same tables in natural numbers, for the kernel checks: each value is stored as value + 8. -/
def AcN (i : ℕ) : ℕ := tgetN 76389160818516 4 i

def BcN (i : ℕ) : ℕ := tgetN 171303587103831 4 i

def CcN (s i : ℕ) : ℕ := tgetN (CcT s) 4 i

theorem Ac_eq (i : Fin 12) : Ac i = (AcN i.val : ℤ) - 8 := rfl

theorem Bc_eq (i : Fin 12) : Bc i = (BcN i.val : ℤ) - 8 := rfl

theorem Cc_eq (s : Fin 15) (i : Fin 12) : Cc s i = (CcN s.val i.val : ℤ) - 8 := rfl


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
theorem cls (P : Fin 15 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11) (h12 : P 12) (h13 : P 13) (h14 : P 14) : ∀ s, P s := by
  intro s
  fin_cases s
  exacts [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]

/-- The change of the potential of facet j along the edge e. -/
def dl (e : Fin 15 × Fin 15 × ℤ × ℤ) (j : Fin 12) : ℤ := Ac j * e.2.2.1 + Bc j * e.2.2.2 + Cc e.2.1 j - Cc e.1 j

theorem E_step : ∀ e ∈ E, ∀ j : Fin 12, dl e j ≤ 1 ∧ -dl e j ≤ 1 := by
  decide +kernel

theorem E_move : ∀ e ∈ E, e.2.2.1 ≠ 0 ∨ e.2.2.2 ≠ 0 ∨ e.1 ≠ e.2.1 := by
  decide +kernel

theorem adj_of_mem (e : Fin 15 × Fin 15 × ℤ × ℤ) (he : e ∈ E) (x y : ℤ) :
    G.Adj (x, y, e.1) (x + e.2.2.1, y + e.2.2.2, e.2.1) := by
  rw [G, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl ⟨e, he, rfl, rfl, rfl, rfl⟩⟩
  intro h
  simp only [Prod.mk.injEq] at h
  rcases E_move e he with h' | h' | h' <;> omega

/-- Along an edge e the potential of facet j changes by dl e j. -/
theorem shift (x y : ℤ) (e : Fin 15 × Fin 15 × ℤ × ℤ) (j : Fin 12) :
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
theorem farkas (x y : ℤ) (s : Fin 15) (a1 b1 a2 b2 a3 b3 i0 : Fin 12) (t1 t2 t3 r l1 l2 l3 l0 : ℤ)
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
def fdN (i j f : ℕ) : ℕ := tgetN 6940598748618095341125677771390060140482677958411451578155525277605009071298327448123313539005551134617408597792070051576232718276538292966733851107789539462489712995980320518051196542647224373187623683744874974450979446493494578367753761738393161617233429700356537550614835995330726797466566996161083021420604389043304449804095561173782232468714224161975167802150566185628126753434470380411407632985700042082074776199806439642934097633856337968774540305354720725535686493169431369862849660708352582550235674008416337532323318998424056361136797400323477725165285731781528971554686051284989478268458568956055358590103967980330359262913399501045434910450215770680120977744060695340386564005348529503991473260592603845504661670288226959660634422105248402222916173471974574672763913308828294556264663090570295086699170474232542126857316984320124665724251797304360839060789844641316165088431602726633069445926082686226107021032222376077187974795312009167838749433616839210920677202470486302630148620324151723690765028845586162808576338322616807746129689485151578721777955822673531383852007285035799269506244679640800767468172227887453737948619063860221310979906898805583323664607167312115794762134534728141541673406118960421487789438806367078986963030699921335633695271635809011840843776 5 ((i * 12 + j) * 6 + f)

def fd (i j : Fin 12) (f : ℕ) : ℤ := (fdN i.val j.val f : ℤ)

def fk1 (i j : Fin 12) : Fin 12 := ⟨fdN i.val j.val 0 % 12, Nat.mod_lt _ (by norm_num)⟩

def fk2 (i j : Fin 12) : Fin 12 := ⟨fdN i.val j.val 1 % 12, Nat.mod_lt _ (by norm_num)⟩

def fm1 (i j : Fin 12) : ℤ := fd i j 2

def fm2 (i j : Fin 12) : ℤ := fd i j 3

def fm0 (i j : Fin 12) : ℤ := fd i j 4

def fmj (i j : Fin 12) : ℤ := fd i j 5

/-- The edges of E by position p, in natural numbers: source and target class, dx + 1, dy + 1, and
the potential changes dl + 8 at entry p * 12 + j. -/
def srcv (p : ℕ) : ℕ := tgetN 30419735174412864327290157769990349151324237410638810044220015599181414826660899747143876608 4 p

def dstv (p : ℕ) : ℕ := tgetN 28102055137037024826360775588946047979390832286092987371827861591590029381836058402627421233 4 p

def dxv (p : ℕ) : ℕ := tgetN 1903002368151783797994174162220702971569984533 2 p

def dyv (p : ℕ) : ℕ := tgetN 1902996923607865378827365184293333866484417809 2 p

def dlvN (p j : ℕ) : ℕ := tgetN 766716682666268486040038610109610379693198860422745429080578167553143882400593344293215553021745126366440850602534671422406044989970042412748780445827924146249758119548120244974722072338410718412879308420649279756613074832197635852431395916705537675823097626947049814538859167339116454930809827670668275458575606455323223369904153245306470844948194516660377676684775832455729254209211499845532660946337647116279738736710025467099261121164839526928019949992587747481913444655823402746828803889420734532944235918819562371092775453557135480122801843580859125537330411969764743413786901405274775976808952541609130598698152019282174858019309169829547114974653364686315993498738913960847508647896613024145823987446360987351467971877503375326683147012372586316639024882364818251296202558647744737989235296655120421181876462003205435218663916168524622409673264525855937404890654677237636254871023678897884514794047680817548345989663588815581280508230737196148382601567209682164954140082780965892647565126735211287334262534796208357635803015540562206557738372822074210953171075061730141761317071121293084791 4 (p * 12 + j)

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

/-- The x and y parts of the far certificate of (i, j) cancel, in natural numbers (Ac = AcN - 8). -/
def farXYN (i j : ℕ) : Bool :=
  (fdN i j 2 * AcN (fdN i j 0 % 12) + fdN i j 3 * AcN (fdN i j 1 % 12) + fdN i j 5 * AcN i + fdN i j 4 * 8 ==
      (fdN i j 2 + fdN i j 3 + fdN i j 4) * AcN i + fdN i j 5 * AcN j) &&
    (fdN i j 2 * BcN (fdN i j 0 % 12) + fdN i j 3 * BcN (fdN i j 1 % 12) + fdN i j 5 * BcN i + fdN i j 4 * 8 ==
      (fdN i j 2 + fdN i j 3 + fdN i j 4) * BcN i + fdN i j 5 * BcN j)

/-- The constants of the far certificate of (i, j) at class s add up to a positive number. -/
def farCN (s i j : ℕ) : Bool :=
  Nat.blt ((fdN i j 2 + fdN i j 3 + fdN i j 4) * CcN s i + fdN i j 5 * (CcN s j + 1))
    (fdN i j 2 * CcN s (fdN i j 0 % 12) + fdN i j 3 * CcN s (fdN i j 1 % 12) + fdN i j 5 * CcN s i +
      fdN i j 4 * 19)

/-- j is i or a neighbor of i around the growth polygon. -/
def nearB (i j : ℕ) : Bool := j == i || j == (i + 1) % 12 || j == (i + 11) % 12

def farOK : Bool := (List.range 12).all fun i => (List.range 12).all fun j => nearB i j || farXYN i j

def farCOK : Bool :=
  (List.range 15).all fun s => (List.range 12).all fun i => (List.range 12).all fun j => nearB i j || farCN s i j

/-- The edge tables agree with E; dl in natural numbers, moved across (Ac = AcN - 8, dx = dxv - 1). -/
def dlOK : Bool :=
  (List.range 76).all fun p =>
    decide ((E.getD p (0, 0, 0, 0)).1.val = srcv p ∧ (E.getD p (0, 0, 0, 0)).2.1.val = dstv p ∧
      (E.getD p (0, 0, 0, 0)).2.2.1 + 1 = (dxv p : ℤ) ∧ (E.getD p (0, 0, 0, 0)).2.2.2 + 1 = (dyv p : ℤ)) &&
    (List.range 12).all fun j =>
      dlvN p j + 1 * AcN j + 8 * dxv p + 1 * BcN j + 8 * dyv p + CcN (srcv p) j ==
        AcN j * dxv p + BcN j * dyv p + 16 + CcN (dstv p) j + 8

/-- The far certificate of (i, j) at class s, in the integers. -/
def farCert (s : Fin 15) (i j : Fin 12) : Prop :=
  0 ≤ fm1 i j ∧ 0 ≤ fm2 i j ∧ 0 ≤ fmj i j ∧ 0 ≤ fm0 i j ∧
    fm1 i j * (Ac (fk1 i j) - Ac i) + fm2 i j * (Ac (fk2 i j) - Ac i) + fmj i j * (Ac i - Ac j) - fm0 i j * Ac i = 0 ∧
    fm1 i j * (Bc (fk1 i j) - Bc i) + fm2 i j * (Bc (fk2 i j) - Bc i) + fmj i j * (Bc i - Bc j) - fm0 i j * Bc i = 0 ∧
    0 < fm1 i j * (Cc s (fk1 i j) - Cc s i - 0) + fm2 i j * (Cc s (fk2 i j) - Cc s i - 0) +
      fmj i j * (Cc s i - Cc s j - 1) + fm0 i j * (11 - Cc s i)

/-- Beyond F = 10, a facet that is not adjacent to a maximal facet i has slack at least 2. -/
theorem far (s : Fin 15) (i j : Fin 12) (hc : farCert s i j) (x y : ℤ)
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
def ruleT : ℕ := 275213649080772939161926241802700668674744014069828800591013996880929027346026746646355408729010576723098201333923009887376498608953765934855564803247845630256742147061824574369674279370432977669267245187474475452629473104413606210231356266973172349646290477677793911933226121159525111818618171439837697669226980604415042419537117849836201491275835642936738314426579570046036838274033949147176564093401054036341844936683309856603717963839079577126095791886553007053945641931845012795296841881931364949132641439551852658839945128216845014345378249810010705134360817273966223827895624136806047567040802334545132074750395689297730713855227391281838429234263396253311435576371855853219528769270904375589768859493225082051965012895135951843467633680203421595634081778572189184152588763931887219157647645943544967575178661569003996955259491243060808194473939509932422309341645790353957251193308362720672182680264416244551786267495718090778303739846820228448766354353665932903018837993921292050817679699993808437731646670644754468686002349288588512204434534284925083437848060964634302881704855301511458532762744045085777116381309552980315303589764000926288931186298705868742655906893523391185023263869162913286731176127522767106509457753920387157956510355148651205788397492644486185515204044842688643495181960864572139335264792627335906653201977142167569954890052381195345809610591515023487380213675105780733596303536099647536695678301724390876599135164347795753543848879457315759301296304315857010277498680558753640033698131030343842725474881454622174794330609981558373171493911709885140296743993523864528393538637257461482702650232959225251381512488740308457399487119892942384865838464807673863577315475587893659888988834965382110038728240893758784675976952273204861727569963245131334669711575387618741442603628222953818670815219935934456964074765936279867989501915233025609381780898483626564252933638494655625026590603345165526477132754915436945645616939520489295081831937594831772267273439536248870400004827863772160326960842838418946102551823596015427325490131052148713571272975677494978439517174669073510120868634537717876112809178143486602551275163808861072012221471451967313316546814081913702557597884408307227973363597445191360972189887185348354861998450062383083538378199667225143949128899070782272992460297980162860975244158053934502846536796272744333332305047473567246496567834174320172292755264274830658528991088448122315855393595334964729390236662326620786688829416290644371228962027513041774643833413553818442806457585519516614121661199575430211861296778454530292877010276781048021135415666655544789780116455126324553473310174279443238448823537518586599754252845300482829341751603443674010541883157607843807772632165732727485415174045244117210961073677468820667595991047588186059520560695320650222626442681589412577324633670563959447220681342691387369232595159006587672581579028914087372725610145005376844217622388494971599394192561476956014244942566943806257445809796927964798507052848121862790250877229580063998001406477028965231062429793902201327912221485654439393632538800492886628407657179582397541292983254053516322299047299696608848780547582346736415570972099957814044855569668329965848794157203101629165323108173306697417655793508719798806470742013720568475915486500125879945988760766281185066485788263036187367629856343762234921864473902135318077596216618247409089878998996143092397286571777212545
def ruleV : ℕ := 4527862276838423925014107657148802010275541169584959707761976335358105102532497465941864073413330426109432873676096927482338817771783296881755747258959511937028609852188850035466442104247037319557738001190931256035187591982540469346241431182101984605085125311924616313282032475842942386979763562312728548268303510184215146111331544637434882679597970610792854564332653254058834494515797283801273726631976275183971217458567674002725996163048764110004974740822427804541224168630103510901384671343599484417460095014831616639573827262641074395065421187827563649527877140615857436296624064517377422834796530463205794224829309597286247414604835293340818643873226318060959945203340245287897564998445379533383265492991161893611229904090957191149539774383401237621310136003319605104376007467445761154431032744241499648972336128432809441953237230180471029401290350284712992593070655579682195965053438869306384754350045760140783947148916181735456851094445077935154745364724026156685203962863950864460696945875488825074810803959064126282453866626298840620715606470295140422641381182144379944328826517622084512658750910770763621227813199764875753801107711914515747569664
def ruleW (s k : ℕ) : ℕ := ruleV >>> (48 * (ruleT >>> (7 * (s * 108 + k)) % 2 ^ 7)) % 2 ^ 48

def rd (s : Fin 15) (i : Fin 12) (c1 c2 : Fin 3) (f : ℕ) : ℤ :=
  tget (ruleW s.val (((i.val * 3 + c1.val) * 3 + c2.val))) 8 128 f

def rk (s : Fin 15) (i : Fin 12) (c1 c2 : Fin 3) : ℕ := (rd s i c1 c2 0).toNat

def re (s : Fin 15) (i : Fin 12) (c1 c2 : Fin 3) : ℕ := (rd s i c1 c2 1).toNat

def r1 (s : Fin 15) (i : Fin 12) (c1 c2 : Fin 3) : ℤ := rd s i c1 c2 2

def r2 (s : Fin 15) (i : Fin 12) (c1 c2 : Fin 3) : ℤ := rd s i c1 c2 3

def r0 (s : Fin 15) (i : Fin 12) (c1 c2 : Fin 3) : ℤ := rd s i c1 c2 4

def rg (s : Fin 15) (i : Fin 12) (c1 c2 : Fin 3) : ℤ := rd s i c1 c2 5

def ruleOK (s : Fin 15) (i : Fin 12) (c1 c2 : Fin 3) : Bool :=
  if rk s i c1 c2 = 0 then
    decide (re s i c1 c2 < 76 ∧ srcv (re s i c1 c2) = s.val ∧ dlvN (re s i c1 c2) i.val + 1 ≤ 8 ∧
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
rules, the rules 6 classes at a time. The kernel checks these pieces one after another and frees
each one's working memory before the next (separate theorems are checked in parallel). -/
theorem tables_ok : farOK = true ∧ farCOK = true ∧ dlOK = true ∧ (∀ s i c1 c2, ruleOK s i c1 c2 = true) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  have h : ∀ q : ℕ, q < 3 → ∀ s : Fin 15, s.val / 6 = q → ∀ i c1 c2, ruleOK s i c1 c2 = true := by
    intro q hq
    interval_cases q <;> decide +kernel
  exact fun s => h _ (by have := s.isLt; omega) s rfl

/-- The far certificates hold in the integers: the natural-number checks moved across. -/
theorem far_cert (s : Fin 15) (i j : Fin 12) (hij : nonadj i j) : farCert s i j := by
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

theorem edge_at (p : ℕ) (hp : p < 76) :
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

theorem edge_tab (p : ℕ) (hp : p < 76) :
    (E.getD p (0, 0, 0, 0)).1.val = srcv p ∧ (E.getD p (0, 0, 0, 0)).2.1.val = dstv p ∧
      (E.getD p (0, 0, 0, 0)).2.2.1 + 1 = (dxv p : ℤ) ∧ (E.getD p (0, 0, 0, 0)).2.2.2 + 1 = (dyv p : ℤ) := by
  have h := tables_ok.2.2.1
  unfold dlOK at h
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact (h p hp).1

theorem point_contra (x y : ℤ) (s : Fin 15) (i : Fin 12) (c1 c2 : ℤ) (u1 u2 u0 : ℤ) (hu0 : 0 < u0)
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
theorem far_step (s : Fin 15) (i : Fin 12) (x y : ℤ) (h : F (x, y, s) = pot (x, y, s) i)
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
theorem farkas_ub (x y : ℤ) (s : Fin 15) (a1 a2 a3 : Fin 12) (t l1 l2 l3 px py q lq : ℤ)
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

theorem box_c0 : ∀ s : Fin 15, 0 < 1 * (Cc s 3 - 10) + 4 * (Cc s 11 - 10) + 0 * (Cc s 0 - 10) + 15 * 4 := by
  decide +kernel

theorem box_c1 : ∀ s : Fin 15, 0 < 4 * (Cc s 5 - 10) + 1 * (Cc s 9 - 10) + 0 * (Cc s 0 - 10) + 15 * 4 := by
  decide +kernel

theorem box_c2 : ∀ s : Fin 15, 0 < 4 * (Cc s 2 - 10) + 1 * (Cc s 5 - 10) + 0 * (Cc s 0 - 10) + 17 * 4 := by
  decide +kernel

theorem box_c3 : ∀ s : Fin 15, 0 < 4 * (Cc s 8 - 10) + 1 * (Cc s 11 - 10) + 0 * (Cc s 0 - 10) + 17 * 4 := by
  decide +kernel

theorem box_c4 : ∀ s : Fin 15, 0 < 4 * (Cc s 5 - (-1)) + 4 * (Cc s 11 - (-1)) + 0 * (Cc s 0 - (-1)) + 0 * 0 := by
  decide +kernel

/-- Every vertex with F at most 10 lies in the cells |x| ≤ 3, |y| ≤ 3 (one certificate per
direction for all classes). -/
theorem near_box (x y : ℤ) (s : Fin 15) (hF : F (x, y, s) ≤ 10) :
    -3 ≤ x ∧ x ≤ 3 ∧ -3 ≤ y ∧ y ≤ 3 := by
  have u := fun k => (le_F (x, y, s) k).trans hF
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hc
  · exact farkas_ub x y s 3 11 0 10 1 4 0 1 0 4 15 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, box_c0 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 5 9 0 10 4 1 0 (-1) 0 4 15 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, box_c1 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 2 5 0 10 4 1 0 0 1 4 17 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, box_c2 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 8 11 0 10 4 1 0 0 (-1) 4 17 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, box_c3 s⟩ (u _) (u _) (u _) (by omega)

theorem F_nonneg (v : V) : 0 ≤ F v := by
  obtain ⟨x, y, s⟩ := v
  by_contra hc
  have u := fun k => (le_F (x, y, s) k).trans (show F (x, y, s) ≤ -1 by omega)
  exact farkas_ub x y s 5 11 0 (-1) 4 4 0 0 0 0 0 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, box_c4 s⟩ (u _) (u _) (u _) (by norm_num)

/-- For the cell (a - 3, b - 3) and class s of the box, the position in E of an edge along which
F descends (0 where none is needed). -/
def hint (a b s : ℕ) : ℕ := 221565051469168662103160433469056383626624665441968790152402539737643968536755109936027937853443670443770019451888204598095896078297427304413345430636425295884801992707582727063045905390356881702427715481267575345490903119305356485876089159198630154493755382446982946107041594903346313233124785776645947155805741166716449017494398190390360385221732863185261283185317566303598330761772986765227761988065356737727445479100091780844580957133607434594464723118451325593021511639862248077562520125286215854112919972121437744702798874780237052517920841665881346635039750441732563228590733493175944232508013948505009228529421365348523774258325965000828777898107124908611206755590036898261379368331289477243018382695363174258923176108612381386818249820258021505252416674869024460234178415531713985225896914423416411372301744418733608090341553038428742981797283780454203344882941252505450944839946062492266484232087028221065853753577898624812478473874964113742007717437256544125188399410511875817484045666460481708208917304957224277521415249810135925042344313324863630890258755691700031399848676108217864188463584363754006155290943942828170310514199801838844601968471260927015606941668264180405007063831043763220556134724968126610764148976235637505122643390496768 >>> (7 * ((a * 7 + b) * 15 + s)) % 2 ^ 7

/-- The near box in natural numbers: at the cell (a - 3, b - 3) and class s, potential i plus
19 + 4 a + 4 b, with non-negative coefficients. -/
def fnt (a b s : ℕ) (i : Fin 12) : ℕ :=
  tgetN 1329167029008 4 i.val * a + tgetN 96243593314323 4 i.val * b + tgetN 5525497238963437308069022082437555429421911580764105427648448645001611363102760951448160273639020097196559345040958181916174981449594995167026417963292388433605197132645020948928665256129817345744637589616014526541277214478724657513769342839348237051290129707590670347087772185262211128612275505737545678735756734510734125475 6 (s * 12 + i.val)

def FN (a b s : ℕ) : ℕ := max (max (max (max (max (max (max (max (max (max (max (fnt a b s 0) (fnt a b s 1)) (fnt a b s 2)) (fnt a b s 3)) (fnt a b s 4)) (fnt a b s 5)) (fnt a b s 6)) (fnt a b s 7)) (fnt a b s 8)) (fnt a b s 9)) (fnt a b s 10)) (fnt a b s 11)

theorem fnt_tab : ∀ s : Fin 15, ∀ i : Fin 12, (tgetN 1329167029008 4 i.val : ℤ) = Ac i + 4 ∧
    (tgetN 96243593314323 4 i.val : ℤ) = Bc i + 4 ∧
    (tgetN 5525497238963437308069022082437555429421911580764105427648448645001611363102760951448160273639020097196559345040958181916174981449594995167026417963292388433605197132645020948928665256129817345744637589616014526541277214478724657513769342839348237051290129707590670347087772185262211128612275505737545678735756734510734125475 6 (s.val * 12 + i.val) : ℤ) = Cc s i - Ac i * 3 - Bc i * 3 + 19 := by
  decide +kernel

theorem fnt_eq (a b : ℕ) (s : Fin 15) (i : Fin 12) :
    (fnt a b s.val i : ℤ) = pot ((a : ℤ) - 3, (b : ℤ) - 3, s) i + (19 + 4 * a + 4 * b) := by
  obtain ⟨h1, h2, h3⟩ := fnt_tab s i
  simp only [fnt, pot]
  push_cast
  rw [h1, h2, h3]
  ring

theorem FN_eq (a b : ℕ) (s : Fin 15) :
    (FN a b s.val : ℤ) = F ((a : ℤ) - 3, (b : ℤ) - 3, s) + (19 + 4 * a + 4 * b) := by
  simp only [FN, F, Nat.cast_max, fnt_eq, max_add_add_right]

/-- Every vertex of the box with F at most 10, other than v0, has a neighbor where F is one less:
the edge at position hint (FN of the neighbor + 1 + (4 + 4) 1 = FN + 4 dx' + 4 dy', with
dx' = dx + 1 and dy' = dy + 1). -/
def nearOK : Bool :=
  (List.range 7).all fun a => (List.range 7).all fun b => (List.range 15).all fun s =>
    Nat.blt (29 + 4 * a + 4 * b) (FN a b s) || (a == 3 && b == 3 && s == 1) ||
      (Nat.blt (hint a b s) 76 && srcv (hint a b s) == s && Nat.ble 1 (a + dxv (hint a b s)) &&
        Nat.ble 1 (b + dyv (hint a b s)) &&
        FN (a + dxv (hint a b s) - 1) (b + dyv (hint a b s) - 1) (dstv (hint a b s)) + 1 + 8 ==
          FN a b s + 4 * dxv (hint a b s) + 4 * dyv (hint a b s))

theorem nearOK_eq : nearOK = true := by
  decide +kernel

theorem near_desc (v : V) (hF : F v ≤ 10) (hv : v ≠ v0) : ∃ w, G.Adj v w ∧ F w + 1 = F v := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨hx1, hx2, hy1, hy2⟩ := near_box x y s hF
  have h := nearOK_eq
  unfold nearOK at h
  simp only [List.all_eq_true, List.mem_range] at h
  have h' := h (x + 3).toNat (by omega) (y + 3).toNat (by omega) s.val s.isLt
  have ex : (((x + 3).toNat : ℕ) : ℤ) - 3 = x := by omega
  have ey : (((y + 3).toNat : ℕ) : ℤ) - 3 = y := by omega
  generalize (x + 3).toNat = a at h' ex
  generalize (y + 3).toNat = b at h' ey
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
    have hs0 : s = 1 := Fin.ext (by rw [h3]; rfl)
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
    have cw1 : (((a + dxv (hint a b s.val) - 1 : ℕ) : ℤ)) - 3 = x + dx := by omega
    have cw2 : (((b + dyv (hint a b s.val) - 1 : ℕ) : ℤ)) - 3 = y + dy := by omega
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
from below, and for n ≥ 7 the other facets lie below by Farkas certificates (`certG_ok`,
`certC_ok`). So each piece is an interval of integers (`piece_eq`), the sphere size is a sum of floor
quotients (`cnt_eq_S`), and shifting n by 36 moves every quotient by an integer (`inner_shift`,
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
def AW (i : ℕ) : ℕ := tgetN 76389160818516 4 i

def BW (i : ℕ) : ℕ := tgetN 171303587103831 4 i

def CW (s i : ℕ) : ℕ := tgetN (CcT s) 4 i

theorem A_W (i : Fin 12) : Ac i = (AW i.val : ℤ) - 8 := rfl

theorem B_W (i : Fin 12) : Bc i = (BW i.val : ℤ) - 8 := rfl

theorem C_W (s : Fin 15) (i : Fin 12) : Cc s i = (CW s.val i.val : ℤ) - 8 := rfl

def gcV (k : ℕ) : ℕ := ctabN 7722845 2 k

def gcN (k : ℕ) : ℤ := (gcV k : ℤ)

def gc (i : Fin 12) : ℤ := gcN i.val

def ApV (k : ℕ) : ℕ := ctabN 3527653282608 4 k

def ApN (k : ℕ) : ℤ := (ApV k : ℤ) - 4

def Ap (i : Fin 12) : ℤ := ApN i.val

def BpV (k : ℕ) : ℕ := ctabN 94044033318963 4 k

def BpN (k : ℕ) : ℤ := (BpV k : ℤ) - 4

def Bp (i : Fin 12) : ℤ := BpN i.val

def alV (k : ℕ) : ℕ := ctabN 5395845 2 k

def alN (k : ℕ) : ℤ := (alV k : ℤ) - 1

def al (i : Fin 12) : ℤ := alN i.val

def beV (k : ℕ) : ℕ := ctabN 10854480 2 k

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
def par (s : Fin 15) (i : Fin 12) (c u : ℤ) : V :=
  (al i * c + Bp i * u, be i * c - Ap i * u, s)

theorem pot_par (s : Fin 15) (i j : Fin 12) (c u : ℤ) :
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

theorem par_inj (s : Fin 15) (i : Fin 12) (c : ℤ) : Function.Injective (par s i c) := by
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
(pot_i ≤ pot_j) plus cf0 times (7 ≤ pot_i) is a contradiction, for every class. -/

def cf1V (k : ℕ) : ℕ := ctabN 895087413823944091950682448264810162640337394862145595030308223723996460340466535979723928758130978611811103620847395968006259809316646811968680762579329358976509446282453563691306868041052325560752901768565817344 5 k

def cf2V (k : ℕ) : ℕ := ctabN 36863536534792749375081917268581205353678071120761666372665880490527341962202084103787690056709626937881289639686935401444844654123852833808162321814155246326434747342443075513794683453683023092630699081433846784 5 k

def cf3V (k : ℕ) : ℕ := ctabN 189421464263176320279915162450710535146270399015425186099377899987995004849203343370801965520856973881014542718860903944732945250023362382634933848194218579426391399559936 4 k

def cf0V (k : ℕ) : ℕ := ctabN 61326893002481082769084746489487050870092370853526326235210942083611188511606676429160702092811412942716807272995283406743501665298515255134168454931495826101817194074368 4 k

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
def certC (s : Fin 15) (i j : Fin 12) : Prop :=
  let h := i - 1
  let k := i + 1
  0 < cf1 i j * (Cc s h - Cc s i + (if h < i then 1 else 0)) +
    cf2 i j * (Cc s k - Cc s i + (if k < i then 1 else 0)) + cf3 i j * (Cc s i - Cc s j) +
    cf0 i j * (7 - Cc s i)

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
    (Nat.add (Nat.add (Nat.add (Nat.mul (cf1V (Nat.add j (Nat.mul 12 i))) (Nat.add (CW s (prevF i)) (ehV i))) (Nat.mul (cf2V (Nat.add j (Nat.mul 12 i))) (Nat.add (CW s (nextF i)) (ekV i)))) (Nat.mul (cf3V (Nat.add j (Nat.mul 12 i))) (CW s i))) (Nat.mul (cf0V (Nat.add j (Nat.mul 12 i))) 15))

def certGK : PLift ((allR 12 fun i => allR 12 fun j => nearB i j || certGN i j) = true) :=
  ⟨by decide +kernel⟩

/-- The constant parts of the certificates for class s. -/
noncomputable def certS (s : ℕ) : Bool := allR 12 fun i => allR 12 fun j => nearB i j || certCN s i j

/-! The constant parts, checked by the kernel in pieces of consecutive classes. -/

def certCK0 : PLift (allI 0 10 certS = true) :=
  ⟨by decide +kernel⟩

def certCK1 : PLift (allI 10 5 certS = true) :=
  ⟨by decide +kernel⟩

theorem cert_ok (s : ℕ) (hs : s < 15) : certS s = true := by
  rcases (show s < 10 ∨ 10 ≤ s by omega) with h | h
  · exact allI_get _ _ _ certCK0.down s (by omega) (by omega)
  · exact allI_get _ _ _ certCK1.down s (by omega) (by omega)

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
theorem certC_ok (s : Fin 15) (i j : Fin 12) (e1 : j ≠ i - 1) (e2 : j ≠ i) (e3 : j ≠ i + 1) :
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
def lev (s : Fin 15) (i : Fin 12) (n : ℤ) : ℤ := (n - Cc s i) / gc i

theorem lev_mul (s : Fin 15) (i : Fin 12) (n : ℤ) (hd : (n - Cc s i) % gc i = 0) :
    gc i * lev s i n = n - Cc s i :=
  Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hd)

/-- The bound R in Dm i j * u ≤ R that says pot_j ≤ n - [j < i] on the piece (s, i). -/
def Rb (s : Fin 15) (i j : Fin 12) (n : ℤ) : ℤ :=
  n - (if j < i then 1 else 0) - ka i j * lev s i n - Cc s j

def hi (s : Fin 15) (i : Fin 12) (n : ℤ) : ℤ := Rb s i (i - 1) n / Dm i (i - 1)

def lo (s : Fin 15) (i : Fin 12) (n : ℤ) : ℤ := -(Rb s i (i + 1) n / (-Dm i (i + 1)))

theorem pot_le_iff (s : Fin 15) (i j : Fin 12) (n u : ℤ) :
    pot (par s i (lev s i n) u) j ≤ n - (if j < i then 1 else 0) ↔ Dm i j * u ≤ Rb s i j n := by
  rw [pot_par, Rb]
  constructor <;> intro h <;> linarith

theorem le_hi_iff (s : Fin 15) (i : Fin 12) (n u : ℤ) :
    u ≤ hi s i n ↔ Dm i (i - 1) * u ≤ Rb s i (i - 1) n := by
  rw [hi, Int.le_ediv_iff_mul_le (orient i).1, mul_comm]

theorem lo_le_iff (s : Fin 15) (i : Fin 12) (n u : ℤ) :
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

theorem pot_par_self (s : Fin 15) (i : Fin 12) (n u : ℤ) (hd : (n - Cc s i) % gc i = 0) :
    pot (par s i (lev s i n) u) i = n := by
  rw [pot_par, ka_self, Dm_self, lev_mul s i n hd]
  ring

/-- From n = 7 on, the points of the interval [lo, hi] are the piece. -/
theorem par_piece (s : Fin 15) (i : Fin 12) (n u : ℤ) (hn : 7 ≤ n)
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
  exact farkas4 (par s i (lev s i n) u) (i - 1) i (i + 1) j _ _ 7 _ _ _ _ ⟨c1, c2, c3, c0⟩ cx cy cc
    (by rw [hi']; exact hh) (by rw [hi']; exact hk) f3 (by rw [hi']; exact hn)

/-- The class constants lie in [-4, 4]: a natural-number check. -/
def cbK : PLift ((allR 15 fun s => allR 12 fun i => Nat.ble (CW s i) 12 && Nat.ble 8 (Nat.add (CW s i) 4)) = true) :=
  ⟨by decide +kernel⟩

theorem Cbound (s : Fin 15) (j : Fin 12) : -4 ≤ Cc s j ∧ Cc s j ≤ 4 := by
  have h := (allR_iff _ _).1 ((allR_iff _ _).1 cbK.down s.val s.isLt) j.val j.isLt
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at h
  rw [C_W]
  omega

/-- The box that holds the sphere F = n. -/
noncomputable def Bx (n : ℤ) : Finset V :=
  Finset.Icc (-(1 * n + 4)) (1 * n + 4) ×ˢ
    (Finset.Icc (-(1 * n + 4)) (1 * n + 4) ×ˢ Finset.univ)

/-! Weighted pairs of facets whose gradients add up to a multiple of an axis direction. -/

def box_pairsK : PLift (1 * Ac 5 + 1 * Ac 6 = 8 ∧ 1 * Bc 5 + 1 * Bc 6 = 0 ∧
    1 * Ac 0 + 1 * Ac 11 = (-8) ∧ 1 * Bc 0 + 1 * Bc 11 = 0 ∧
    1 * Ac 8 + 1 * Ac 9 = 0 ∧ 1 * Bc 8 + 1 * Bc 9 = 8 ∧
    1 * Ac 2 + 1 * Ac 3 = 0 ∧ 1 * Bc 2 + 1 * Bc 3 = (-8)) :=
  ⟨by decide +kernel⟩

theorem box_pairs : 1 * Ac 5 + 1 * Ac 6 = 8 ∧ 1 * Bc 5 + 1 * Bc 6 = 0 ∧
    1 * Ac 0 + 1 * Ac 11 = (-8) ∧ 1 * Bc 0 + 1 * Bc 11 = 0 ∧
    1 * Ac 8 + 1 * Ac 9 = 0 ∧ 1 * Bc 8 + 1 * Bc 9 = 8 ∧
    1 * Ac 2 + 1 * Ac 3 = 0 ∧ 1 * Bc 2 + 1 * Bc 3 = (-8) := box_pairsK.down

/-- Each weighted pair of facets bounds one coordinate by F. -/
theorem coord_le (x y : ℤ) (s : Fin 15) :
    8 * x ≤ 2 * F (x, y, s) + 8 ∧
    8 * (-x) ≤ 2 * F (x, y, s) + 8 ∧
    8 * y ≤ 2 * F (x, y, s) + 8 ∧
    8 * (-y) ≤ 2 * F (x, y, s) + 8 := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := box_pairs
  have e0 : 1 * pot (x, y, s) 5 + 1 * pot (x, y, s) 6 =
      8 * x + 1 * Cc s 5 + 1 * Cc s 6 := by
    simp only [pot]; linear_combination x * p1 + y * p2
  have q0 := le_F (x, y, s) 5
  have r0 := le_F (x, y, s) 6
  have k0 := Cbound s 5
  have l0 := Cbound s 6
  have e1 : 1 * pot (x, y, s) 0 + 1 * pot (x, y, s) 11 =
      8 * (-x) + 1 * Cc s 0 + 1 * Cc s 11 := by
    simp only [pot]; linear_combination x * p3 + y * p4
  have q1 := le_F (x, y, s) 0
  have r1 := le_F (x, y, s) 11
  have k1 := Cbound s 0
  have l1 := Cbound s 11
  have e2 : 1 * pot (x, y, s) 8 + 1 * pot (x, y, s) 9 =
      8 * y + 1 * Cc s 8 + 1 * Cc s 9 := by
    simp only [pot]; linear_combination x * p5 + y * p6
  have q2 := le_F (x, y, s) 8
  have r2 := le_F (x, y, s) 9
  have k2 := Cbound s 8
  have l2 := Cbound s 9
  have e3 : 1 * pot (x, y, s) 2 + 1 * pot (x, y, s) 3 =
      8 * (-y) + 1 * Cc s 2 + 1 * Cc s 3 := by
    simp only [pot]; linear_combination x * p7 + y * p8
  have q3 := le_F (x, y, s) 2
  have r3 := le_F (x, y, s) 3
  have k3 := Cbound s 2
  have l3 := Cbound s 3
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem mem_Bx (v : V) (n : ℤ) (h : F v ≤ n) : v ∈ Bx n := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨b1, b2, b3, b4⟩ := coord_le x y s
  have h0 := F_nonneg (x, y, s)
  simp only [Bx, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true]
  omega

/-- The piece of the sphere F = n with class s and first maximal facet i. -/
noncomputable def PF (s : Fin 15) (i : Fin 12) (n : ℤ) : Finset V :=
  (Bx n).filter (fun v => v.2.2 = s ∧ F v = n ∧ fi v = i)

theorem piece_eq (s : Fin 15) (i : Fin 12) (n : ℤ) (hn : 7 ≤ n) :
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
def inner (s : Fin 15) (i : Fin 12) (n : ℤ) : ℤ :=
  if (n - Cc s i) % gc i = 0 then hi s i n + 1 - lo s i n else 0

theorem card_piece (s : Fin 15) (i : Fin 12) (n : ℤ) (hn : 7 ≤ n) :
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

theorem cnt_eq_sum (n : ℤ) : cnt n = ∑ p : Fin 15 × Fin 12, (PF p.1 p.2 n).card := by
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
def S (n : ℤ) : ℤ := ∑ p : Fin 15 × Fin 12, inner p.1 p.2 n

/-! Shifting n by 36 = gc i * Lq i moves each quotient of a piece length by an integer. -/

def LqV (k : ℕ) : ℕ := ctabN 2670824911404285444900 6 k

def LqN (k : ℕ) : ℤ := (LqV k : ℤ)

def Lq (i : Fin 12) : ℤ := LqN i.val

def mhV (k : ℕ) : ℕ := ctabN 5102301967057425 5 k

def mhN (k : ℕ) : ℤ := (mhV k : ℤ) - 8

def mh (i : Fin 12) : ℤ := mhN i.val

def mkV (k : ℕ) : ℕ := ctabN 630522777555715200 5 k

def mkN (k : ℕ) : ℤ := (mkV k : ℤ) - 8

def mk (i : Fin 12) : ℤ := mkN i.val

def shift_okK : PLift (∀ i : Fin 12, (36 : ℤ) = gc i * Lq i ∧ 36 - ka i (i - 1) * Lq i = Dm i (i - 1) * mh i ∧ 36 - ka i (i + 1) * Lq i = (-Dm i (i + 1)) * mk i) :=
  ⟨by decide +kernel⟩

theorem shift_ok : ∀ i : Fin 12, (36 : ℤ) = gc i * Lq i ∧ 36 - ka i (i - 1) * Lq i = Dm i (i - 1) * mh i ∧ 36 - ka i (i + 1) * Lq i = (-Dm i (i + 1)) * mk i := shift_okK.down

theorem inner_shift (s : Fin 15) (i : Fin 12) (n : ℤ) :
    inner s i (n + 36) = inner s i n + (if (n - Cc s i) % gc i = 0 then mh i + mk i else 0) := by
  obtain ⟨e0, e1, e2⟩ := shift_ok i
  have hg := (prim i).2.2.1
  have hx : n + 36 - Cc s i = (n - Cc s i) + gc i * Lq i := by linear_combination e0
  have hm : (n + 36 - Cc s i) % gc i = (n - Cc s i) % gc i := by
    rw [hx, Int.add_mul_emod_self_left]
  have hl : lev s i (n + 36) = lev s i n + Lq i := by
    rw [lev, lev, hx, Int.add_mul_ediv_left _ _ (ne_of_gt hg)]
  have r1 : Rb s i (i - 1) (n + 36) = Rb s i (i - 1) n + Dm i (i - 1) * mh i := by
    rw [← e1]; simp only [Rb, hl]; ring
  have r2 : Rb s i (i + 1) (n + 36) = Rb s i (i + 1) n + (-Dm i (i + 1)) * mk i := by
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
  ∑ q : Fin 15 × Fin 12, (if (n - Cc q.1 q.2) % gc q.2 = 0 then mh q.2 + mk q.2 else 0)

theorem S_shift (n : ℤ) : S (n + 36) = S n + Gs n := by
  simp only [S, Gs, inner_shift, Finset.sum_add_distrib]

theorem Gs_periodic (x q : ℤ) : Gs (x + 36 * q) = Gs x := by
  simp only [Gs]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have e : x + 36 * q - Cc r.1 r.2 = (x - Cc r.1 r.2) + gc r.2 * (Lq r.2 * q) := by
    linear_combination q * (shift_ok r.2).1
  rw [e, Int.add_mul_emod_self_left]

/-! ## The period in natural numbers

On the line of facet i a piece length is (uh i c + vh)/dh i + (uk i c + vk)/dk i + 1 at level c. From
the window start, n = 7 + r with r < 36: the level is QQ - 0 + tauN with tauN = (PP + r) / gc i, on
the levels with gc i ∣ PP + r, and the two numerators plus dh i WH, dk i WK are the natural numbers
numH, numK (`piece_facts`, `inner_nat`). -/

def uhPV (k : ℕ) : ℕ := ctabN 565386 2 k

def uhMV (k : ℕ) : ℕ := ctabN 9570592 2 k

def ukPV (k : ℕ) : ℕ := ctabN 10619424 2 k

def ukMV (k : ℕ) : ℕ := ctabN 548998 2 k

def dhV (k : ℕ) : ℕ := ctabN 162217568995640 4 k

def dkV (k : ℕ) : ℕ := ctabN 144689823193145 4 k

def mhkV (k : ℕ) : ℕ := ctabN 13044597345 3 k

def uh (i : Fin 12) : ℤ := (uhPV i.val : ℤ) - uhMV i.val

def uk (i : Fin 12) : ℤ := (ukPV i.val : ℤ) - ukMV i.val

def dh (i : Fin 12) : ℤ := dhV i.val

def dk (i : Fin 12) : ℤ := dkV i.val

def tab_facetK : PLift (∀ i : Fin 12, uh i = gc i - ka i (i - 1) ∧ dh i = Dm i (i - 1) ∧ uk i = gc i - ka i (i + 1) ∧ dk i = -Dm i (i + 1) ∧ (mhkV i.val : ℤ) = mh i + mk i) :=
  ⟨by decide +kernel⟩

theorem tab_facet : ∀ i : Fin 12, uh i = gc i - ka i (i - 1) ∧ dh i = Dm i (i - 1) ∧ uk i = gc i - ka i (i + 1) ∧ dk i = -Dm i (i + 1) ∧ (mhkV i.val : ℤ) = mh i + mk i := tab_facetK.down

def PP (s i : ℕ) : ℕ := ctabN 151406753459095012449006174143957647870027159161316253272434217549701779702280353843130432836412017601446400 2 (Nat.add i (Nat.mul 12 s))

def QQ (s i : ℕ) : ℕ := ctabN 2809424574942993267958739378816011263459967052402292121593887141333544783021376760858068385051053362291594556890386543550873879837073690068342048250894431500760674371706001522629818003158021676823982083039957191128870 4 (Nat.add i (Nat.mul 12 s))

def AH (s i : ℕ) : ℕ := ctabN 19145527302108060737570202539451839961079808340667041723080723350591118270842492163694786413637508183775507277503273052528607648974468887739049895855906372877166984435642184565648052798955495881320055611375106480605633990515875360333928570708585284248437820537663031404 5 (Nat.add i (Nat.mul 12 s))

def AK (s i : ℕ) : ℕ := ctabN 4269524195539503572087021716913090855342155634493237972516672029180203803500490376279616789261412975867253370530398758591856027622286529980906604439973516693941670205799416688752832870997092169382020562953964009968463432793966147243117130675619598168818240606352236001350 5 (Nat.add i (Nat.mul 12 s))

def WH (s i : ℕ) : ℕ := ctabN 3577397598049759346740321557274248912489788777895653151566705741636675554445505913541465974625806607437497767315010506913157419850898375720553484779818688058633937193411452829489550166298438591344256674740226943748608 4 (Nat.add i (Nat.mul 12 s))

def WK (s i : ℕ) : ℕ := ctabN 13495536976806728549996180434558209082515950490820137343299606189362053797072126163388214093491004923034685994087335990649103187449955199991122046874725234935588706777500563964644990856975180215956204042207415541850 4 (Nat.add i (Nat.mul 12 s))

/-- The constants of every piece at the window start, a natural-number check. -/
noncomputable def pieceOK : Bool :=
  allR 15 fun s => allR 12 fun i =>
    Nat.blt (PP s i) (gcV i) &&
    Nat.beq 15 (Nat.add (Nat.add (Nat.mul (gcV i) (QQ s i)) (PP s i)) (CW s i)) &&
    Nat.beq (Nat.add (Nat.add (Nat.add (Nat.add (AH s i) (Nat.mul (uhMV i) (QQ s i))) (CW s (prevF i))) (ehV i)) (Nat.mul (uhMV i) (LqV i)))
      (Nat.add (Nat.add (Nat.mul (uhPV i) (QQ s i)) (CW s i)) (Nat.mul (dhV i) (WH s i))) &&
    Nat.beq (Nat.add (Nat.add (Nat.add (Nat.add (AK s i) (Nat.mul (ukMV i) (QQ s i))) (CW s (nextF i))) (ekV i)) (Nat.mul (ukMV i) (LqV i)))
      (Nat.add (Nat.add (Nat.mul (ukPV i) (QQ s i)) (CW s i)) (Nat.mul (dkV i) (WK s i)))

def pieceOK_eqK : PLift (pieceOK = true) :=
  ⟨by decide +kernel⟩

theorem pieceOK_eq : pieceOK = true := pieceOK_eqK.down

theorem piece_facts (s : Fin 15) (i : Fin 12) :
    PP s.val i.val < gcV i.val ∧
    (7 : ℤ) - Cc s i = gc i * ((QQ s.val i.val : ℤ) - 0) + PP s.val i.val ∧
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

/-- Piece (s, i) at n = 7 + r: the level step, whether the level has points, the two numerators
shifted by WH and WK, and the length plus WH + WK. -/
def tauN (s i r : ℕ) : ℕ := Nat.div (Nat.add (PP s i) r) (gcV i)

def divN (s i r : ℕ) : Bool := Nat.beq (Nat.mod (Nat.add (PP s i) r) (gcV i)) 0

def numH (s i r : ℕ) : ℕ :=
  Nat.add (Nat.add (AH s i) (Nat.mul (uhPV i) (tauN s i r))) (Nat.mul (uhMV i) (Nat.sub (LqV i) (tauN s i r)))

def numK (s i r : ℕ) : ℕ :=
  Nat.add (Nat.add (AK s i) (Nat.mul (ukPV i) (tauN s i r))) (Nat.mul (ukMV i) (Nat.sub (LqV i) (tauN s i r)))

def lenN (s i r : ℕ) : ℕ := Nat.add (Nat.add (Nat.div (numH s i r) (dhV i)) (Nat.div (numK s i r) (dkV i))) 1

def wN (s i : ℕ) : ℕ := Nat.add (WH s i) (WK s i)

/-- The length of piece (s, i) at 7 + r from its natural-number form. -/
def innerZ (s i r : ℕ) : ℤ := if divN s i r = true then (lenN s i r : ℤ) - (wN s i : ℤ) else 0

theorem ediv_shift (X : ℤ) (N W d : ℕ) (hd : 0 < d) (h : X + d * W = N) :
    X / d = ((N / d : ℕ) : ℤ) - W := by
  rw [Int.natCast_ediv, show X = (N : ℤ) + (-(W : ℤ)) * d by linear_combination h,
    Int.add_mul_ediv_right _ _ (by exact_mod_cast hd.ne')]
  ring

theorem div_nat (s : Fin 15) (i : Fin 12) (r : ℕ) :
    ((7 : ℤ) + r - Cc s i) % gc i = 0 ↔ divN s.val i.val r = true := by
  obtain ⟨-, hQ, -, -⟩ := piece_facts s i
  rw [show (7 : ℤ) + r - Cc s i = ((PP s.val i.val + r : ℕ) : ℤ) + gc i * ((QQ s.val i.val : ℤ) - 0) by
    push_cast; linear_combination hQ, Int.add_mul_emod_self_left]
  simp only [divN, Nat.beq_eq, Nat.add_eq, nmod]
  rw [show gc i = ((gcV i.val : ℕ) : ℤ) from rfl, ← Int.natCast_emod, Nat.cast_eq_zero]

theorem inner_nat (s : Fin 15) (i : Fin 12) (r : ℕ) (hr : r < 36) :
    inner s i ((7 : ℤ) + r) = innerZ s.val i.val r := by
  obtain ⟨hP, hQ, hAh, hAk⟩ := piece_facts s i
  obtain ⟨f1, f2, f3, f4, -⟩ := tab_facet i
  obtain ⟨o1, o2⟩ := orient i
  have hL : (36 : ℤ) = gc i * Lq i := (shift_ok i).1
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
      have h2 : 36 = gcV i.val * LqV i.val := by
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
    have hl : lev s i ((7 : ℤ) + r) = ((QQ s.val i.val : ℤ) - 0) + tauN s.val i.val r := by
      rw [lev, show (7 : ℤ) + r - Cc s i = gc i * (((QQ s.val i.val : ℤ) - 0) + tauN s.val i.val r) by
        linear_combination hQ + hτg, Int.mul_ediv_cancel_left _ (ne_of_gt (prim i).2.2.1)]
    have hka : ka i (i - 1) = gc i - uh i := by linarith
    have hkb : ka i (i + 1) = gc i - uk i := by linarith
    have kh : Rb s i (i - 1) ((7 : ℤ) + r) + (dhV i.val : ℤ) * (WH s.val i.val : ℤ) =
        (numH s.val i.val r : ℤ) := by
      simp only [numH, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
      push_cast [Nat.cast_sub hτ]
      rw [Rb, hl, hka]
      simp only [uh, dh] at hAh ⊢
      linear_combination hQ + hτg - hAh
    have kk : Rb s i (i + 1) ((7 : ℤ) + r) + (dkV i.val : ℤ) * (WK s.val i.val : ℤ) =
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

def dtabV (k : ℕ) : ℕ := ctabN 390057440321401287965005684821035953019965608468508013678795275994634899617673235712200 8 k

def tblV (k : ℕ) : ℕ := ctabN 390019139876932915029347659230330576053045130400463665059435858707486659093186821032965 8 k

def initV (k : ℕ) : ℕ := ctabN 1 1 k

/-- The step of the closed form at residue t mod 36. -/
def dv (t : ℕ) : ℕ := dtabV (t % 36)

/-- The sequence in closed form: b(n + 36) = b(n) + dv (n - 1) for n ≥ 1. -/
def b (n : ℕ) : ℕ :=
  if n < 1 then initV n else dv (n - 1) * ((n - 1) / 36) + tblV ((n - 1) % 36)

theorem b_step (n : ℕ) (hn : 1 ≤ n) : b (n + 36) = b n + dv (n - 1) := by
  rw [b, b, if_neg (show ¬ (n + 36 < 1) by omega), if_neg (show ¬ (n < 1) by omega),
    show n + 36 - 1 = n - 1 + 36 by omega, dv, dv, Nat.add_mod_right,
    Nat.add_div_right _ (by norm_num : 0 < 36)]
  ring

theorem b_shift (n : ℕ) (hn : 1 ≤ n) : b (n + 36) = b n + 1 * dv (n - 1) := by
  rw [b, b, if_neg (show ¬ (n + 36 < 1) by omega), if_neg (show ¬ (n < 1) by omega),
    show n + 36 - 1 = n - 1 + 36 * 1 by omega, dv, dv, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 36)]
  ring

/-- b on the residue class of 1 + j mod 36. -/
theorem b_res (k j : ℕ) (hj : j < 36) : b (36 * k + (1 + j)) = dv j * k + tblV j := by
  rw [b, if_neg (show ¬ (36 * k + (1 + j) < 1) by omega),
    show 36 * k + (1 + j) - 1 = j + 36 * k by omega, dv, dv, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 36), Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt hj]
  ring

/-- The window at n = 7 + r: every piece length is nonnegative, the closed form agrees with b, and
the growth over 36 terms agrees with the steps. -/
noncomputable def periodR (r : ℕ) : Bool :=
  (allR 15 fun s => allR 12 fun i => !divN s i r || Nat.ble (wN s i) (lenN s i r)) &&
    Nat.beq (sumR 15 fun s => sumR 12 fun i => cond (divN s i r) (Nat.sub (lenN s i r) (wN s i)) 0)
      (b (Nat.add 7 r)) &&
    Nat.beq (sumR 15 fun s => sumR 12 fun i => cond (divN s i r) (mhkV i) 0)
      (Nat.mul 1 (dv (Nat.add 6 r)))

/-! The window n = 7, ..., 42, checked by the kernel in pieces of consecutive levels. -/

def periodK0 : PLift (allI 0 8 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK1 : PLift (allI 8 8 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK2 : PLift (allI 16 8 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK3 : PLift (allI 24 8 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK4 : PLift (allI 32 4 periodR = true) :=
  ⟨by decide +kernel⟩

theorem period_facts (r : ℕ) (hr : r < 36) :
    (∀ s, s < 15 → ∀ i, i < 12 → divN s i r = true → wN s i ≤ lenN s i r) ∧
    (sumR 15 fun s => sumR 12 fun i => cond (divN s i r) (lenN s i r - wN s i) 0) = b (7 + r) ∧
    (sumR 15 fun s => sumR 12 fun i => cond (divN s i r) (mhkV i) 0) = 1 * dv (6 + r) := by
  have h : periodR r = true := by
    rcases (show r < 8 ∨ (8 ≤ r ∧ r < 16) ∨ (16 ≤ r ∧ r < 24) ∨ (24 ≤ r ∧ r < 32) ∨ 32 ≤ r by omega) with h | h | h | h | h
    · exact allI_get _ _ _ periodK0.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK1.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK2.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK3.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK4.down r (by omega) (by omega)
  simp only [periodR, Bool.and_eq_true, Nat.beq_eq, Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun s hs i hi hd => ?_, h2, h3⟩
  have h4 := (allR_iff _ _).1 ((allR_iff _ _).1 h1 s hs) i hi
  rw [hd] at h4
  simpa using h4

theorem innerZ_eq (s i r : ℕ) (hs : s < 15) (hi : i < 12) (hr : r < 36) :
    innerZ s i r = ((cond (divN s i r) (lenN s i r - wN s i) 0 : ℕ) : ℤ) := by
  rw [innerZ]
  cases hd : divN s i r
  · simp
  · rw [if_pos rfl, cond_true, Nat.cast_sub ((period_facts r hr).1 s hs i hi hd)]

theorem sumR2 (f : ℕ → ℕ → ℕ) :
    ((sumR 15 fun s => sumR 12 fun i => f s i : ℕ) : ℤ) = ∑ q : Fin 15 × Fin 12, (f q.1.val q.2.val : ℤ) := by
  rw [Fintype.sum_prod_type, sumR_eq, Nat.cast_sum,
    ← Fin.sum_univ_eq_sum_range (fun s => ((sumR 12 fun i => f s i : ℕ) : ℤ)) 15]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [sumR_eq, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range (fun i => (f s.val i : ℤ)) 12]

theorem S_window (r : ℕ) (hr : r < 36) : S ((7 : ℤ) + r) = b (7 + r) := by
  have h := congrArg (Nat.cast : ℕ → ℤ) (period_facts r hr).2.1
  rw [sumR2] at h
  rw [← h, S]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [inner_nat q.1 q.2 r hr, innerZ_eq _ _ _ q.1.isLt q.2.isLt hr]

theorem Gs_window (r : ℕ) (hr : r < 36) : Gs ((7 : ℤ) + r) = ((1 * dv (6 + r) : ℕ) : ℤ) := by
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

/-- Every piece length is nonnegative from n = 7 on: checked on one period, then shifted. -/
theorem inner_nonneg (s : Fin 15) (i : Fin 12) (n : ℤ) (hn : 7 ≤ n) : 0 ≤ inner s i n := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 7 + t := ⟨(n - 7).toNat, by omega⟩
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ht : t < 36
    · rw [inner_nat s i t ht, innerZ_eq _ _ _ s.isLt i.isLt ht]
      exact Nat.cast_nonneg _
    · have := ih (t - 36) (by omega) (by omega)
      have e : (7 : ℤ) + t = (7 + (t - 36 : ℕ)) + 36 := by
        push_cast [Nat.cast_sub (by omega : 36 ≤ t)]; ring
      rw [e, inner_shift]
      have hpos : 0 ≤ mh i + mk i := by
        rw [← (tab_facet i).2.2.2.2]
        exact Nat.cast_nonneg _
      split_ifs <;> linarith

theorem cnt_eq_S (n : ℤ) (hn : 7 ≤ n) : (cnt n : ℤ) = S n := by
  rw [cnt_eq_sum, S, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [card_piece p.1 p.2 n hn]
  exact Int.toNat_of_nonneg (inner_nonneg p.1 p.2 n hn)

/-- The growth of b over 36 terms is that of S, from the window by periodicity. -/
theorem grow (n : ℕ) (hn : 7 ≤ n) : (1 : ℤ) * (dv (n - 1) : ℤ) = Gs n := by
  have hr : (n - 7) % 36 < 36 := Nat.mod_lt _ (by norm_num)
  have e1 : (n : ℤ) = ((7 : ℤ) + (((n - 7) % 36 : ℕ) : ℤ)) + 36 * (((n - 7) / 36 : ℕ) : ℤ) := by
    omega
  have e2 : dv (n - 1) = dv (6 + (n - 7) % 36) := by
    simp only [dv]
    congr 1
    omega
  rw [e1, Gs_periodic, Gs_window _ hr, e2]
  push_cast
  ring

theorem S_eq_b (n : ℕ) (hn : 7 ≤ n) : S n = b n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 43
    · obtain ⟨r, rfl⟩ : ∃ r, n = 7 + r := ⟨n - 7, by omega⟩
      push_cast
      exact S_window r (by omega)
    · have h1 := ih (n - 36) (by omega) (by omega)
      have h2 := S_shift ((n - 36 : ℕ) : ℤ)
      have h3 := b_shift (n - 36) (by omega)
      have h4 := grow (n - 36) (by omega)
      rw [show n - 36 + 36 = n by omega] at h3
      rw [show ((n - 36 : ℕ) : ℤ) + 36 = n by omega] at h2
      rw [h2, h1, h3]
      push_cast
      linarith

/-! ## The small spheres

The points with F ≤ 6 lie in the box -2 ≤ x ≤ 2, -2 ≤ y ≤ 2 (`small_box`). In natural-number
coordinates a = x + 2, b = y + 2 every potential is PtN - NtN (`pot_box`), so F is their largest
difference FN (`F_FN`), and the kernel counts the box points on each level (`smallOK`). -/

theorem small_box (x y : ℤ) (s : Fin 15) (h : F (x, y, s) ≤ 6) :
    -2 ≤ x ∧ x ≤ 2 ∧ -2 ≤ y ∧ y ≤ 2 := by
  obtain ⟨b1, b2, b3, b4⟩ := coord_le x y s
  omega

/-- Potential i at the box point ((a : ℤ) - 2, (b : ℤ) - 2, s) is PtN i a b s - NtN i a b. -/
def PtN (i a b s : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.mul (AW i) a) 32) (Nat.mul (BW i) b)) (CW s i)

def NtN (i a b : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.mul (AW i) 2) (Nat.mul (BW i) 2)) 8) (Nat.add (Nat.mul 8 a) (Nat.mul 8 b))

theorem pot_box (a b : ℕ) (s : Fin 15) (i : Fin 12) :
    pot ((a : ℤ) - 2, (b : ℤ) - 2, s) i = (PtN i.val a b s.val : ℤ) - NtN i.val a b := by
  simp only [pot, PtN, NtN, A_W, B_W, C_W, Nat.add_eq, Nat.mul_eq]
  push_cast
  ring

/-- F at the box point (a, b, s), in natural numbers. -/
noncomputable def FN (a b s : ℕ) : ℕ := maxR 12 fun i => Nat.sub (PtN i a b s) (NtN i a b)

theorem F_FN (a b : ℕ) (s : Fin 15) : F ((a : ℤ) - 2, (b : ℤ) - 2, s) = (FN a b s.val : ℤ) := by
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
  sumR 5 fun a => sumR 5 fun b => sumR 15 fun s => cond (Nat.beq (FN a b s) f) 1 0

/-- The small sphere f agrees with b. -/
noncomputable def smallR (f : ℕ) : Bool := Nat.beq (cntB f) (b f)

/-! The small spheres 0 .. 6, checked by the kernel in pieces of consecutive levels. -/

def smallK0 : PLift (allI 0 7 smallR = true) :=
  ⟨by decide +kernel⟩

theorem small_eq (n : ℕ) (h1 : 0 ≤ n) (h2 : n < 7) : cntB n = b n := by
  have h : smallR n = true := by
    exact allI_get _ _ _ smallK0.down n (by omega) (by omega)
  simpa only [smallR, Nat.beq_eq] using h

/-- The box points by natural-number coordinates. -/
def ib (q : ℕ × ℕ × Fin 15) : V := ((q.1 : ℤ) - 2, (q.2.1 : ℤ) - 2, q.2.2)

theorem ib_inj : Function.Injective ib := by
  rintro ⟨a, b, s⟩ ⟨a', b', s'⟩ h
  simp only [ib, Prod.mk.injEq] at h
  obtain ⟨h1, h2, rfl⟩ := h
  have e1 : a = a' := by omega
  have e2 : b = b' := by omega
  rw [e1, e2]

theorem cnt_small (f : ℕ) (hf : f ≤ 6) : cnt f = cntB f := by
  have hs : {v : V | F v = (f : ℤ)} = ↑(((Finset.range 5 ×ˢ (Finset.range 5 ×ˢ Finset.univ)).filter
      (fun q : ℕ × ℕ × Fin 15 => FN q.1 q.2.1 q.2.2.val = f)).image ib) := by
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
  rw [sumR_eq, ← Fin.sum_univ_eq_sum_range (fun s => cond (Nat.beq (FN a b s) f) 1 0) 15]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  dsimp only
  cases h : Nat.beq (FN a b s.val) f
  · rw [if_neg (Nat.ne_of_beq_eq_false h)]
    rfl
  · rw [if_pos (Nat.eq_of_beq_eq_true h)]
    rfl

/-! ## The coordination sequence

`a n` counts the level set F = n (`a_eq_cnt`, from `dist_eq`). The terms below 7 are counted in the
box, those from 7 on are S(n), and both agree with the closed form b (`a_eq_b`). The step from n to
n + 36, the closed form per residue (`a_closed`), the controls, the recurrence and the g.f. follow,
their base cases checked by the kernel on b. -/

/-- The sphere of radius n in the graph is the level set F = n. -/
theorem a_eq_cnt (n : ℕ) : a n = cnt n := by
  rw [a, cnt]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, dist_eq]
  have := F_nonneg v
  omega

theorem a_eq_S (n : ℕ) (hn : 7 ≤ n) : (a n : ℤ) = S n := by
  rw [a_eq_cnt]
  exact cnt_eq_S n (by exact_mod_cast hn)

/-- The coordination sequence in closed form. -/
theorem a_eq_b (n : ℕ) : a n = b n := by
  rcases (show n < 7 ∨ 7 ≤ n by omega) with h | h
  · rw [a_eq_cnt, cnt_small _ (by omega)]
    exact small_eq n (by omega) h
  · have h1 := a_eq_S n h
    rw [S_eq_b n h] at h1
    exact_mod_cast h1

def dconst_baseK : PLift (∀ r : ℕ, r < 36 → dtabV r = 200) :=
  ⟨by decide +kernel⟩

theorem dconst_base : ∀ r : ℕ, r < 36 → dtabV r = 200 := dconst_baseK.down

theorem dv_const : ∀ t : ℕ, dv t = 200 := by
  intro t
  rw [dv]
  exact dconst_base _ (Nat.mod_lt _ (by norm_num))

/-- The step a(n + 36) = a(n) + 200 for n ≥ 1. -/
theorem a_step (n : ℕ) (hn : 1 ≤ n) : a (n + 36) = a n + 200 := by
  rw [a_eq_b, a_eq_b, b_step n hn, dv_const]

/-! The steps and the values on one period, by the kernel in pieces of 8 residues, and the closed form
per residue on each piece. -/

def closedK0 : PLift (dv 0 = 200 ∧ tblV 0 = 5 ∧ dv 1 = 200 ∧ tblV 1 = 12 ∧ dv 2 = 200 ∧ tblV 2 = 17 ∧ dv 3 = 200 ∧ tblV 3 = 24 ∧ dv 4 = 200 ∧ tblV 4 = 27 ∧ dv 5 = 200 ∧ tblV 5 = 32 ∧ dv 6 = 200 ∧ tblV 6 = 37 ∧ dv 7 = 200 ∧ tblV 7 = 46) :=
  ⟨by decide +kernel⟩

def closedK1 : PLift (dv 8 = 200 ∧ tblV 8 = 51 ∧ dv 9 = 200 ∧ tblV 9 = 54 ∧ dv 10 = 200 ∧ tblV 10 = 61 ∧ dv 11 = 200 ∧ tblV 11 = 68 ∧ dv 12 = 200 ∧ tblV 12 = 75 ∧ dv 13 = 200 ∧ tblV 13 = 76 ∧ dv 14 = 200 ∧ tblV 14 = 81 ∧ dv 15 = 200 ∧ tblV 15 = 88) :=
  ⟨by decide +kernel⟩

def closedK2 : PLift (dv 16 = 200 ∧ tblV 16 = 97 ∧ dv 17 = 200 ∧ tblV 17 = 100 ∧ dv 18 = 200 ∧ tblV 18 = 103 ∧ dv 19 = 200 ∧ tblV 19 = 112 ∧ dv 20 = 200 ∧ tblV 20 = 119 ∧ dv 21 = 200 ∧ tblV 21 = 124 ∧ dv 22 = 200 ∧ tblV 22 = 125 ∧ dv 23 = 200 ∧ tblV 23 = 132) :=
  ⟨by decide +kernel⟩

def closedK3 : PLift (dv 24 = 200 ∧ tblV 24 = 139 ∧ dv 25 = 200 ∧ tblV 25 = 146 ∧ dv 26 = 200 ∧ tblV 26 = 149 ∧ dv 27 = 200 ∧ tblV 27 = 154 ∧ dv 28 = 200 ∧ tblV 28 = 163 ∧ dv 29 = 200 ∧ tblV 29 = 168 ∧ dv 30 = 200 ∧ tblV 30 = 173 ∧ dv 31 = 200 ∧ tblV 31 = 176) :=
  ⟨by decide +kernel⟩

def closedK4 : PLift (dv 32 = 200 ∧ tblV 32 = 183 ∧ dv 33 = 200 ∧ tblV 33 = 188 ∧ dv 34 = 200 ∧ tblV 34 = 195 ∧ dv 35 = 200 ∧ tblV 35 = 200) :=
  ⟨by decide +kernel⟩

theorem a_closed0 (k : ℕ) :
    a (36 * k + 1) = 200 * k + 5 ∧
    a (36 * k + 2) = 200 * k + 12 ∧
    a (36 * k + 3) = 200 * k + 17 ∧
    a (36 * k + 4) = 200 * k + 24 ∧
    a (36 * k + 5) = 200 * k + 27 ∧
    a (36 * k + 6) = 200 * k + 32 ∧
    a (36 * k + 7) = 200 * k + 37 ∧
    a (36 * k + 8) = 200 * k + 46 := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15⟩ := closedK0.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 36 * k + 1 = 36 * k + (1 + 0) from rfl, b_res k 0 (by decide), c0, c1]
  · rw [show 36 * k + 2 = 36 * k + (1 + 1) from rfl, b_res k 1 (by decide), c2, c3]
  · rw [show 36 * k + 3 = 36 * k + (1 + 2) from rfl, b_res k 2 (by decide), c4, c5]
  · rw [show 36 * k + 4 = 36 * k + (1 + 3) from rfl, b_res k 3 (by decide), c6, c7]
  · rw [show 36 * k + 5 = 36 * k + (1 + 4) from rfl, b_res k 4 (by decide), c8, c9]
  · rw [show 36 * k + 6 = 36 * k + (1 + 5) from rfl, b_res k 5 (by decide), c10, c11]
  · rw [show 36 * k + 7 = 36 * k + (1 + 6) from rfl, b_res k 6 (by decide), c12, c13]
  · rw [show 36 * k + 8 = 36 * k + (1 + 7) from rfl, b_res k 7 (by decide), c14, c15]

theorem a_closed1 (k : ℕ) :
    a (36 * k + 9) = 200 * k + 51 ∧
    a (36 * k + 10) = 200 * k + 54 ∧
    a (36 * k + 11) = 200 * k + 61 ∧
    a (36 * k + 12) = 200 * k + 68 ∧
    a (36 * k + 13) = 200 * k + 75 ∧
    a (36 * k + 14) = 200 * k + 76 ∧
    a (36 * k + 15) = 200 * k + 81 ∧
    a (36 * k + 16) = 200 * k + 88 := by
  obtain ⟨c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31⟩ := closedK1.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 36 * k + 9 = 36 * k + (1 + 8) from rfl, b_res k 8 (by decide), c16, c17]
  · rw [show 36 * k + 10 = 36 * k + (1 + 9) from rfl, b_res k 9 (by decide), c18, c19]
  · rw [show 36 * k + 11 = 36 * k + (1 + 10) from rfl, b_res k 10 (by decide), c20, c21]
  · rw [show 36 * k + 12 = 36 * k + (1 + 11) from rfl, b_res k 11 (by decide), c22, c23]
  · rw [show 36 * k + 13 = 36 * k + (1 + 12) from rfl, b_res k 12 (by decide), c24, c25]
  · rw [show 36 * k + 14 = 36 * k + (1 + 13) from rfl, b_res k 13 (by decide), c26, c27]
  · rw [show 36 * k + 15 = 36 * k + (1 + 14) from rfl, b_res k 14 (by decide), c28, c29]
  · rw [show 36 * k + 16 = 36 * k + (1 + 15) from rfl, b_res k 15 (by decide), c30, c31]

theorem a_closed2 (k : ℕ) :
    a (36 * k + 17) = 200 * k + 97 ∧
    a (36 * k + 18) = 200 * k + 100 ∧
    a (36 * k + 19) = 200 * k + 103 ∧
    a (36 * k + 20) = 200 * k + 112 ∧
    a (36 * k + 21) = 200 * k + 119 ∧
    a (36 * k + 22) = 200 * k + 124 ∧
    a (36 * k + 23) = 200 * k + 125 ∧
    a (36 * k + 24) = 200 * k + 132 := by
  obtain ⟨c32, c33, c34, c35, c36, c37, c38, c39, c40, c41, c42, c43, c44, c45, c46, c47⟩ := closedK2.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 36 * k + 17 = 36 * k + (1 + 16) from rfl, b_res k 16 (by decide), c32, c33]
  · rw [show 36 * k + 18 = 36 * k + (1 + 17) from rfl, b_res k 17 (by decide), c34, c35]
  · rw [show 36 * k + 19 = 36 * k + (1 + 18) from rfl, b_res k 18 (by decide), c36, c37]
  · rw [show 36 * k + 20 = 36 * k + (1 + 19) from rfl, b_res k 19 (by decide), c38, c39]
  · rw [show 36 * k + 21 = 36 * k + (1 + 20) from rfl, b_res k 20 (by decide), c40, c41]
  · rw [show 36 * k + 22 = 36 * k + (1 + 21) from rfl, b_res k 21 (by decide), c42, c43]
  · rw [show 36 * k + 23 = 36 * k + (1 + 22) from rfl, b_res k 22 (by decide), c44, c45]
  · rw [show 36 * k + 24 = 36 * k + (1 + 23) from rfl, b_res k 23 (by decide), c46, c47]

theorem a_closed3 (k : ℕ) :
    a (36 * k + 25) = 200 * k + 139 ∧
    a (36 * k + 26) = 200 * k + 146 ∧
    a (36 * k + 27) = 200 * k + 149 ∧
    a (36 * k + 28) = 200 * k + 154 ∧
    a (36 * k + 29) = 200 * k + 163 ∧
    a (36 * k + 30) = 200 * k + 168 ∧
    a (36 * k + 31) = 200 * k + 173 ∧
    a (36 * k + 32) = 200 * k + 176 := by
  obtain ⟨c48, c49, c50, c51, c52, c53, c54, c55, c56, c57, c58, c59, c60, c61, c62, c63⟩ := closedK3.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show 36 * k + 25 = 36 * k + (1 + 24) from rfl, b_res k 24 (by decide), c48, c49]
  · rw [show 36 * k + 26 = 36 * k + (1 + 25) from rfl, b_res k 25 (by decide), c50, c51]
  · rw [show 36 * k + 27 = 36 * k + (1 + 26) from rfl, b_res k 26 (by decide), c52, c53]
  · rw [show 36 * k + 28 = 36 * k + (1 + 27) from rfl, b_res k 27 (by decide), c54, c55]
  · rw [show 36 * k + 29 = 36 * k + (1 + 28) from rfl, b_res k 28 (by decide), c56, c57]
  · rw [show 36 * k + 30 = 36 * k + (1 + 29) from rfl, b_res k 29 (by decide), c58, c59]
  · rw [show 36 * k + 31 = 36 * k + (1 + 30) from rfl, b_res k 30 (by decide), c60, c61]
  · rw [show 36 * k + 32 = 36 * k + (1 + 31) from rfl, b_res k 31 (by decide), c62, c63]

theorem a_closed4 (k : ℕ) :
    a (36 * k + 33) = 200 * k + 183 ∧
    a (36 * k + 34) = 200 * k + 188 ∧
    a (36 * k + 35) = 200 * k + 195 ∧
    a (36 * k + 36) = 200 * k + 200 := by
  obtain ⟨c64, c65, c66, c67, c68, c69, c70, c71⟩ := closedK4.down
  simp only [a_eq_b]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show 36 * k + 33 = 36 * k + (1 + 32) from rfl, b_res k 32 (by decide), c64, c65]
  · rw [show 36 * k + 34 = 36 * k + (1 + 33) from rfl, b_res k 33 (by decide), c66, c67]
  · rw [show 36 * k + 35 = 36 * k + (1 + 34) from rfl, b_res k 34 (by decide), c68, c69]
  · rw [show 36 * k + 36 = 36 * k + (1 + 35) from rfl, b_res k 35 (by decide), c70, c71]

/-- The closed form per residue of n mod 36, for n ≥ 1. -/
theorem a_closed (k : ℕ) :
    a (36 * k + 1) = 200 * k + 5 ∧
    a (36 * k + 2) = 200 * k + 12 ∧
    a (36 * k + 3) = 200 * k + 17 ∧
    a (36 * k + 4) = 200 * k + 24 ∧
    a (36 * k + 5) = 200 * k + 27 ∧
    a (36 * k + 6) = 200 * k + 32 ∧
    a (36 * k + 7) = 200 * k + 37 ∧
    a (36 * k + 8) = 200 * k + 46 ∧
    a (36 * k + 9) = 200 * k + 51 ∧
    a (36 * k + 10) = 200 * k + 54 ∧
    a (36 * k + 11) = 200 * k + 61 ∧
    a (36 * k + 12) = 200 * k + 68 ∧
    a (36 * k + 13) = 200 * k + 75 ∧
    a (36 * k + 14) = 200 * k + 76 ∧
    a (36 * k + 15) = 200 * k + 81 ∧
    a (36 * k + 16) = 200 * k + 88 ∧
    a (36 * k + 17) = 200 * k + 97 ∧
    a (36 * k + 18) = 200 * k + 100 ∧
    a (36 * k + 19) = 200 * k + 103 ∧
    a (36 * k + 20) = 200 * k + 112 ∧
    a (36 * k + 21) = 200 * k + 119 ∧
    a (36 * k + 22) = 200 * k + 124 ∧
    a (36 * k + 23) = 200 * k + 125 ∧
    a (36 * k + 24) = 200 * k + 132 ∧
    a (36 * k + 25) = 200 * k + 139 ∧
    a (36 * k + 26) = 200 * k + 146 ∧
    a (36 * k + 27) = 200 * k + 149 ∧
    a (36 * k + 28) = 200 * k + 154 ∧
    a (36 * k + 29) = 200 * k + 163 ∧
    a (36 * k + 30) = 200 * k + 168 ∧
    a (36 * k + 31) = 200 * k + 173 ∧
    a (36 * k + 32) = 200 * k + 176 ∧
    a (36 * k + 33) = 200 * k + 183 ∧
    a (36 * k + 34) = 200 * k + 188 ∧
    a (36 * k + 35) = 200 * k + 195 ∧
    a (36 * k + 36) = 200 * k + 200 := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7⟩ := a_closed0 k
  obtain ⟨x8, x9, x10, x11, x12, x13, x14, x15⟩ := a_closed1 k
  obtain ⟨x16, x17, x18, x19, x20, x21, x22, x23⟩ := a_closed2 k
  obtain ⟨x24, x25, x26, x27, x28, x29, x30, x31⟩ := a_closed3 k
  obtain ⟨x32, x33, x34, x35⟩ := a_closed4 k
  exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35⟩

def controlsK : PLift ((List.range 50).map b = [1, 5, 12, 17, 24, 27, 32, 37, 46, 51, 54, 61, 68, 75, 76, 81, 88, 97, 100, 103, 112, 119, 124, 125, 132, 139, 146, 149, 154, 163, 168, 173, 176, 183, 188, 195, 200, 205, 212, 217, 224, 227, 232, 237, 246, 251, 254, 261, 268, 275]) :=
  ⟨by decide +kernel⟩

/-- Controls: the entry's data a(0..49). -/
theorem controls : (List.range 50).map a =
    [1, 5, 12, 17, 24, 27, 32, 37, 46, 51, 54, 61, 68, 75, 76, 81, 88, 97, 100, 103, 112, 119, 124, 125, 132, 139, 146, 149, 154, 163, 168, 173, 176, 183, 188, 195, 200, 205, 212, 217, 224, 227, 232, 237, 246, 251, 254, 261, 268, 275] := by
  rw [show a = b from funext a_eq_b]
  exact controlsK.down

/-! The steps satisfy the recurrence, on one period of the residues (negative terms moved across). -/

def drec_baseK : PLift (∀ t : ℕ, t < 36 → dv (t + 12) + dv (t + 10) + dv (t + 2) + dv (t + 0) = dv (t + 11) + dv (t + 9) + dv (t + 3) + dv (t + 1)) :=
  ⟨by decide +kernel⟩

theorem drec_base : ∀ t : ℕ, t < 36 → dv (t + 12) + dv (t + 10) + dv (t + 2) + dv (t + 0) = dv (t + 11) + dv (t + 9) + dv (t + 3) + dv (t + 1) := drec_baseK.down

theorem drec (t : ℕ) : (dv (t + 12) : ℤ) = (dv (t + 11) : ℤ) - (dv (t + 10) : ℤ) + (dv (t + 9) : ℤ) + (dv (t + 3) : ℤ) - (dv (t + 2) : ℤ) + (dv (t + 1) : ℤ) - (dv (t + 0) : ℤ) := by
  have e : ∀ o : ℕ, dv (t + o) = dv (t % 36 + o) := fun o => by
    rw [dv, dv, Nat.mod_add_mod]
  rw [e 0, e 1, e 2, e 3, e 9, e 10, e 11, e 12]
  have h := congrArg (Nat.cast : ℕ → ℤ) (drec_base (t % 36) (Nat.mod_lt _ (by norm_num)))
  push_cast at h
  linarith

/-! The recurrence on its first 36 terms, by the kernel (negative terms moved across). -/

def recur_baseK : PLift (∀ q : ℕ, q < 36 → b (q + 13) + b (q + 11) + b (q + 3) + b (q + 1) = b (q + 12) + b (q + 10) + b (q + 4) + b (q + 2)) :=
  ⟨by decide +kernel⟩

theorem recur_base : ∀ q : ℕ, q < 36 → b (q + 13) + b (q + 11) + b (q + 3) + b (q + 1) = b (q + 12) + b (q + 10) + b (q + 4) + b (q + 2) := recur_baseK.down

theorem b_recur (q : ℕ) : (b (q + 13) : ℤ) = b (q + 12) - b (q + 11) + b (q + 10) + b (q + 4) - b (q + 3) + b (q + 2) - b (q + 1) := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rcases (show q < 36 ∨ 36 ≤ q by omega) with hq | hq
    · have h := congrArg (Nat.cast : ℕ → ℤ) (recur_base q hq)
      push_cast at h
      linarith
    · obtain ⟨v, rfl⟩ : ∃ v, q = v + 36 := ⟨q - 36, by omega⟩
      have h0 : (b (v + 13) : ℤ) = b (v + 12) - b (v + 11) + b (v + 10) + b (v + 4) - b (v + 3) + b (v + 2) - b (v + 1) := ih (v + 0) (by omega)
      have hd := drec v
      have s1 : (b (v + 37) : ℤ) = b (v + 1) + dv (v + 0) := by
        have h := b_step (v + 1) (le_trans (by decide : 1 ≤ 1) (Nat.le_add_left _ v))
        rw [show v + 1 + 36 = v + 37 from Nat.add_assoc _ _ _,
          show v + 1 - 1 = v + 0 from Nat.add_sub_assoc (by decide : 1 ≤ 1) v] at h
        exact_mod_cast h
      have s2 : (b (v + 38) : ℤ) = b (v + 2) + dv (v + 1) := by
        have h := b_step (v + 2) (le_trans (by decide : 1 ≤ 2) (Nat.le_add_left _ v))
        rw [show v + 2 + 36 = v + 38 from Nat.add_assoc _ _ _,
          show v + 2 - 1 = v + 1 from Nat.add_sub_assoc (by decide : 1 ≤ 2) v] at h
        exact_mod_cast h
      have s3 : (b (v + 39) : ℤ) = b (v + 3) + dv (v + 2) := by
        have h := b_step (v + 3) (le_trans (by decide : 1 ≤ 3) (Nat.le_add_left _ v))
        rw [show v + 3 + 36 = v + 39 from Nat.add_assoc _ _ _,
          show v + 3 - 1 = v + 2 from Nat.add_sub_assoc (by decide : 1 ≤ 3) v] at h
        exact_mod_cast h
      have s4 : (b (v + 40) : ℤ) = b (v + 4) + dv (v + 3) := by
        have h := b_step (v + 4) (le_trans (by decide : 1 ≤ 4) (Nat.le_add_left _ v))
        rw [show v + 4 + 36 = v + 40 from Nat.add_assoc _ _ _,
          show v + 4 - 1 = v + 3 from Nat.add_sub_assoc (by decide : 1 ≤ 4) v] at h
        exact_mod_cast h
      have s10 : (b (v + 46) : ℤ) = b (v + 10) + dv (v + 9) := by
        have h := b_step (v + 10) (le_trans (by decide : 1 ≤ 10) (Nat.le_add_left _ v))
        rw [show v + 10 + 36 = v + 46 from Nat.add_assoc _ _ _,
          show v + 10 - 1 = v + 9 from Nat.add_sub_assoc (by decide : 1 ≤ 10) v] at h
        exact_mod_cast h
      have s11 : (b (v + 47) : ℤ) = b (v + 11) + dv (v + 10) := by
        have h := b_step (v + 11) (le_trans (by decide : 1 ≤ 11) (Nat.le_add_left _ v))
        rw [show v + 11 + 36 = v + 47 from Nat.add_assoc _ _ _,
          show v + 11 - 1 = v + 10 from Nat.add_sub_assoc (by decide : 1 ≤ 11) v] at h
        exact_mod_cast h
      have s12 : (b (v + 48) : ℤ) = b (v + 12) + dv (v + 11) := by
        have h := b_step (v + 12) (le_trans (by decide : 1 ≤ 12) (Nat.le_add_left _ v))
        rw [show v + 12 + 36 = v + 48 from Nat.add_assoc _ _ _,
          show v + 12 - 1 = v + 11 from Nat.add_sub_assoc (by decide : 1 ≤ 12) v] at h
        exact_mod_cast h
      have s13 : (b (v + 49) : ℤ) = b (v + 13) + dv (v + 12) := by
        have h := b_step (v + 13) (le_trans (by decide : 1 ≤ 13) (Nat.le_add_left _ v))
        rw [show v + 13 + 36 = v + 49 from Nat.add_assoc _ _ _,
          show v + 13 - 1 = v + 12 from Nat.add_sub_assoc (by decide : 1 ≤ 13) v] at h
        exact_mod_cast h
      show (b (v + 49) : ℤ) = b (v + 48) - b (v + 47) + b (v + 46) + b (v + 40) - b (v + 39) + b (v + 38) - b (v + 37)
      linear_combination s13 - (1) * s12 - (-1) * s11 - (1) * s10 - (1) * s4 - (-1) * s3 - (1) * s2 - (-1) * s1 + h0 + hd

/-- The recurrence. -/
theorem recur : ∀ n : ℕ, 12 < n → (a n : ℤ) = a (n - 1) - a (n - 2) + a (n - 3) + a (n - 9) - a (n - 10) + a (n - 11) - a (n - 12) := by
  intro n hn
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 13 := ⟨n - 13, by omega⟩
  rw [show q + 13 - 1 = q + 12 from Nat.add_sub_assoc (by decide : 1 ≤ 13) q, show q + 13 - 2 = q + 11 from Nat.add_sub_assoc (by decide : 2 ≤ 13) q, show q + 13 - 3 = q + 10 from Nat.add_sub_assoc (by decide : 3 ≤ 13) q, show q + 13 - 9 = q + 4 from Nat.add_sub_assoc (by decide : 9 ≤ 13) q, show q + 13 - 10 = q + 3 from Nat.add_sub_assoc (by decide : 10 ≤ 13) q, show q + 13 - 11 = q + 2 from Nat.add_sub_assoc (by decide : 11 ≤ 13) q, show q + 13 - 12 = q + 1 from Nat.add_sub_assoc (by decide : 12 ≤ 13) q]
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

/-- The coefficients of A * DEN and NUM agree below 13, in natural numbers (negative terms moved
across). -/
def gfL (n : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (b n) (bk n 2)) (bk n 10)) (bk n 12)

def gfR (n : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (bk n 1) (bk n 3)) (bk n 9)) (bk n 11)) (ind n 0)) (Nat.mul 4 (ind n 1))) (Nat.mul 8 (ind n 2))) (Nat.mul 9 (ind n 3))) (Nat.mul 14 (ind n 4))) (Nat.mul 8 (ind n 5))) (Nat.mul 12 (ind n 6))) (Nat.mul 8 (ind n 7))) (Nat.mul 14 (ind n 8))) (Nat.mul 9 (ind n 9))) (Nat.mul 8 (ind n 10))) (Nat.mul 4 (ind n 11))) (ind n 12)

def gfK : PLift ((allR 13 fun n => Nat.beq (gfL n) (gfR n)) = true) :=
  ⟨by decide +kernel⟩

/-- The coefficient identity of the g.f. below 13, from the kernel check. -/
theorem gf_low (n : ℕ) (hn : n < 13) :
    1 * (b (n) : ℚ) - 1 * (if 1 ≤ n then (b (n - 1) : ℚ) else 0) + 1 * (if 2 ≤ n then (b (n - 2) : ℚ) else 0) - 1 * (if 3 ≤ n then (b (n - 3) : ℚ) else 0) - 1 * (if 9 ≤ n then (b (n - 9) : ℚ) else 0) + 1 * (if 10 ≤ n then (b (n - 10) : ℚ) else 0) - 1 * (if 11 ≤ n then (b (n - 11) : ℚ) else 0) + 1 * (if 12 ≤ n then (b (n - 12) : ℚ) else 0) =
      (if n = 0 then (1 : ℚ) else 0) * 1 + (if n = 1 then (1 : ℚ) else 0) * 4 + (if n = 2 then (1 : ℚ) else 0) * 8 + (if n = 3 then (1 : ℚ) else 0) * 9 + (if n = 4 then (1 : ℚ) else 0) * 14 + (if n = 5 then (1 : ℚ) else 0) * 8 + (if n = 6 then (1 : ℚ) else 0) * 12 + (if n = 7 then (1 : ℚ) else 0) * 8 + (if n = 8 then (1 : ℚ) else 0) * 14 + (if n = 9 then (1 : ℚ) else 0) * 9 + (if n = 10 then (1 : ℚ) else 0) * 8 + (if n = 11 then (1 : ℚ) else 0) * 4 + (if n = 12 then (1 : ℚ) else 0) * 1 := by
  have h := (allR_iff _ _).1 gfK.down n hn
  rw [Nat.beq_eq] at h
  have hq := congrArg (Nat.cast : ℕ → ℚ) h
  simp only [gfL, gfR, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    Nat.cast_zero, cast_bk, cast_ind] at hq
  linarith

/-- The coefficient identity of the g.f. from 13 on, from the recurrence. -/
theorem gf_high (q : ℕ) :
    1 * (b (q + 13) : ℚ) - 1 * (if 1 ≤ q + 13 then (b (q + 13 - 1) : ℚ) else 0) + 1 * (if 2 ≤ q + 13 then (b (q + 13 - 2) : ℚ) else 0) - 1 * (if 3 ≤ q + 13 then (b (q + 13 - 3) : ℚ) else 0) - 1 * (if 9 ≤ q + 13 then (b (q + 13 - 9) : ℚ) else 0) + 1 * (if 10 ≤ q + 13 then (b (q + 13 - 10) : ℚ) else 0) - 1 * (if 11 ≤ q + 13 then (b (q + 13 - 11) : ℚ) else 0) + 1 * (if 12 ≤ q + 13 then (b (q + 13 - 12) : ℚ) else 0) =
      (if q + 13 = 0 then (1 : ℚ) else 0) * 1 + (if q + 13 = 1 then (1 : ℚ) else 0) * 4 + (if q + 13 = 2 then (1 : ℚ) else 0) * 8 + (if q + 13 = 3 then (1 : ℚ) else 0) * 9 + (if q + 13 = 4 then (1 : ℚ) else 0) * 14 + (if q + 13 = 5 then (1 : ℚ) else 0) * 8 + (if q + 13 = 6 then (1 : ℚ) else 0) * 12 + (if q + 13 = 7 then (1 : ℚ) else 0) * 8 + (if q + 13 = 8 then (1 : ℚ) else 0) * 14 + (if q + 13 = 9 then (1 : ℚ) else 0) * 9 + (if q + 13 = 10 then (1 : ℚ) else 0) * 8 + (if q + 13 = 11 then (1 : ℚ) else 0) * 4 + (if q + 13 = 12 then (1 : ℚ) else 0) * 1 := by
  have h : (b (q + 13) : ℤ) = b (q + 12) - b (q + 11) + b (q + 10) + b (q + 4) - b (q + 3) + b (q + 2) - b (q + 1) := b_recur (q + 0)
  have hq := congrArg (fun z : ℤ => (z : ℚ)) h
  push_cast at hq
  simp only [show q + 13 - 1 = q + 12 from Nat.add_sub_assoc (by decide : 1 ≤ 13) q, show q + 13 - 2 = q + 11 from Nat.add_sub_assoc (by decide : 2 ≤ 13) q, show q + 13 - 3 = q + 10 from Nat.add_sub_assoc (by decide : 3 ≤ 13) q, show q + 13 - 9 = q + 4 from Nat.add_sub_assoc (by decide : 9 ≤ 13) q, show q + 13 - 10 = q + 3 from Nat.add_sub_assoc (by decide : 10 ≤ 13) q, show q + 13 - 11 = q + 2 from Nat.add_sub_assoc (by decide : 11 ≤ 13) q, show q + 13 - 12 = q + 1 from Nat.add_sub_assoc (by decide : 12 ≤ 13) q, show 1 ≤ q + 13 from le_trans (by decide : 1 ≤ 13) (Nat.le_add_left 13 q), show 2 ≤ q + 13 from le_trans (by decide : 2 ≤ 13) (Nat.le_add_left 13 q), show 3 ≤ q + 13 from le_trans (by decide : 3 ≤ 13) (Nat.le_add_left 13 q), show 9 ≤ q + 13 from le_trans (by decide : 9 ≤ 13) (Nat.le_add_left 13 q), show 10 ≤ q + 13 from le_trans (by decide : 10 ≤ 13) (Nat.le_add_left 13 q), show 11 ≤ q + 13 from le_trans (by decide : 11 ≤ 13) (Nat.le_add_left 13 q), show 12 ≤ q + 13 from le_trans (by decide : 12 ≤ 13) (Nat.le_add_left 13 q), show ¬ q + 13 = 0 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 13) (Nat.le_add_left 13 q)), show ¬ q + 13 = 1 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 1 < 13) (Nat.le_add_left 13 q)), show ¬ q + 13 = 2 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 2 < 13) (Nat.le_add_left 13 q)), show ¬ q + 13 = 3 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 3 < 13) (Nat.le_add_left 13 q)), show ¬ q + 13 = 4 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 4 < 13) (Nat.le_add_left 13 q)), show ¬ q + 13 = 5 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 5 < 13) (Nat.le_add_left 13 q)), show ¬ q + 13 = 6 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 6 < 13) (Nat.le_add_left 13 q)), show ¬ q + 13 = 7 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 7 < 13) (Nat.le_add_left 13 q)), show ¬ q + 13 = 8 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 8 < 13) (Nat.le_add_left 13 q)), show ¬ q + 13 = 9 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 9 < 13) (Nat.le_add_left 13 q)), show ¬ q + 13 = 10 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 10 < 13) (Nat.le_add_left 13 q)), show ¬ q + 13 = 11 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 11 < 13) (Nat.le_add_left 13 q)), show ¬ q + 13 = 12 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 12 < 13) (Nat.le_add_left 13 q)), if_true, if_false]
  linear_combination (1) * hq

open PowerSeries in
/-- The denominator times A, as a sum of monomials. -/
theorem gf_den (A : ℚ⟦X⟧) : A * (X ^ 12 - X ^ 11 + X ^ 10 - X ^ 9 - X ^ 3 + X ^ 2 - X + 1) = C 1 * A - C 1 * (A * X ^ 1) + C 1 * (A * X ^ 2) - C 1 * (A * X ^ 3) - C 1 * (A * X ^ 9) + C 1 * (A * X ^ 10) - C 1 * (A * X ^ 11) + C 1 * (A * X ^ 12) := by
  simp only [map_one]
  ring

open PowerSeries in
/-- The numerator as a sum of monomials. -/
theorem gf_num : (X ^ 12 + 4 * X ^ 11 + 8 * X ^ 10 + 9 * X ^ 9 + 14 * X ^ 8 + 8 * X ^ 7 + 12 * X ^ 6 + 8 * X ^ 5 + 14 * X ^ 4 + 9 * X ^ 3 + 8 * X ^ 2 + 4 * X + 1 : ℚ⟦X⟧) = X ^ 0 * C 1 + X ^ 1 * C 4 + X ^ 2 * C 8 + X ^ 3 * C 9 + X ^ 4 * C 14 + X ^ 5 * C 8 + X ^ 6 * C 12 + X ^ 7 * C 8 + X ^ 8 * C 14 + X ^ 9 * C 9 + X ^ 10 * C 8 + X ^ 11 * C 4 + X ^ 12 * C 1 := by
  simp only [map_ofNat, map_one]
  ring

open PowerSeries in
/-- The generating function. -/
theorem gf : PowerSeries.mk (fun n => (a n : ℚ)) * (X ^ 12 - X ^ 11 + X ^ 10 - X ^ 9 - X ^ 3 + X ^ 2 - X + 1) =
      X ^ 12 + 4 * X ^ 11 + 8 * X ^ 10 + 9 * X ^ 9 + 14 * X ^ 8 + 8 * X ^ 7 + 12 * X ^ 6 + 8 * X ^ 5 + 14 * X ^ 4 + 9 * X ^ 3 + 8 * X ^ 2 + 4 * X + 1 := by
  set A : ℚ⟦X⟧ := PowerSeries.mk (fun n => (a n : ℚ)) with hA
  rw [gf_den A, gf_num]
  ext n
  have hc : ∀ k, coeff k A = (b k : ℚ) := fun k => by rw [hA, coeff_mk, a_eq_b]
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_C, coeff_X_pow, coeff_mul_X_pow', hc]
  rcases Nat.lt_or_ge n 13 with hn | hn
  · linarith [gf_low n hn]
  · obtain ⟨q, rfl⟩ : ∃ q, n = q + 13 := ⟨n - 13, by omega⟩
    linarith [gf_high q]

end Count

open PowerSeries in
/-- The generating function. -/
theorem gf : PowerSeries.mk (fun n => (a n : ℚ)) * (X ^ 12 - X ^ 11 + X ^ 10 - X ^ 9 - X ^ 3 + X ^ 2 - X + 1) =
      X ^ 12 + 4 * X ^ 11 + 8 * X ^ 10 + 9 * X ^ 9 + 14 * X ^ 8 + 8 * X ^ 7 + 12 * X ^ 6 + 8 * X ^ 5 + 14 * X ^ 4 + 9 * X ^ 3 + 8 * X ^ 2 + 4 * X + 1 := Count.gf

/-- The recurrence. -/
theorem recur : ∀ n : ℕ, 12 < n → (a n : ℤ) = a (n - 1) - a (n - 2) + a (n - 3) + a (n - 9) - a (n - 10) + a (n - 11) - a (n - 12) := Count.recur

/-- Controls: the entry's data a(0..49). -/
theorem controls : (List.range 50).map a =
    [1, 5, 12, 17, 24, 27, 32, 37, 46, 51, 54, 61, 68, 75, 76, 81, 88, 97, 100, 103, 112, 119, 124, 125, 132, 139, 146, 149, 154, 163, 168, 173, 176, 183, 188, 195, 200, 205, 212, 217, 224, 227, 232, 237, 246, 251, 254, 261, 268, 275] := Count.controls

/-- The step a(n + 36) = a(n) + 200 for n ≥ 1. -/
theorem a_step (n : ℕ) (hn : 1 ≤ n) : a (n + 36) = a n + 200 := Count.a_step n hn

/-- The closed form per residue of n mod 36, for n ≥ 1. -/
theorem a_closed (k : ℕ) :
    a (36 * k + 1) = 200 * k + 5 ∧
    a (36 * k + 2) = 200 * k + 12 ∧
    a (36 * k + 3) = 200 * k + 17 ∧
    a (36 * k + 4) = 200 * k + 24 ∧
    a (36 * k + 5) = 200 * k + 27 ∧
    a (36 * k + 6) = 200 * k + 32 ∧
    a (36 * k + 7) = 200 * k + 37 ∧
    a (36 * k + 8) = 200 * k + 46 ∧
    a (36 * k + 9) = 200 * k + 51 ∧
    a (36 * k + 10) = 200 * k + 54 ∧
    a (36 * k + 11) = 200 * k + 61 ∧
    a (36 * k + 12) = 200 * k + 68 ∧
    a (36 * k + 13) = 200 * k + 75 ∧
    a (36 * k + 14) = 200 * k + 76 ∧
    a (36 * k + 15) = 200 * k + 81 ∧
    a (36 * k + 16) = 200 * k + 88 ∧
    a (36 * k + 17) = 200 * k + 97 ∧
    a (36 * k + 18) = 200 * k + 100 ∧
    a (36 * k + 19) = 200 * k + 103 ∧
    a (36 * k + 20) = 200 * k + 112 ∧
    a (36 * k + 21) = 200 * k + 119 ∧
    a (36 * k + 22) = 200 * k + 124 ∧
    a (36 * k + 23) = 200 * k + 125 ∧
    a (36 * k + 24) = 200 * k + 132 ∧
    a (36 * k + 25) = 200 * k + 139 ∧
    a (36 * k + 26) = 200 * k + 146 ∧
    a (36 * k + 27) = 200 * k + 149 ∧
    a (36 * k + 28) = 200 * k + 154 ∧
    a (36 * k + 29) = 200 * k + 163 ∧
    a (36 * k + 30) = 200 * k + 168 ∧
    a (36 * k + 31) = 200 * k + 173 ∧
    a (36 * k + 32) = 200 * k + 176 ∧
    a (36 * k + 33) = 200 * k + 183 ∧
    a (36 * k + 34) = 200 * k + 188 ∧
    a (36 * k + 35) = 200 * k + 195 ∧
    a (36 * k + 36) = 200 * k + 200 := Count.a_closed k

open PowerSeries in
/-- main of the statement, word for word. -/
theorem conjecture :
    PowerSeries.mk (fun n => (a n : ℚ)) * (X ^ 12 - X ^ 11 + X ^ 10 - X ^ 9 - X ^ 3 + X ^ 2 - X + 1) =
      X ^ 12 + 4 * X ^ 11 + 8 * X ^ 10 + 9 * X ^ 9 + 14 * X ^ 8 + 8 * X ^ 7 + 12 * X ^ 6 + 8 * X ^ 5 + 14 * X ^ 4 + 9 * X ^ 3 + 8 * X ^ 2 + 4 * X + 1 ∧
    ∀ n : ℕ, 12 < n → (a n : ℤ) = a (n - 1) - a (n - 2) + a (n - 3) + a (n - 9) - a (n - 10) + a (n - 11) - a (n - 12) :=
  ⟨gf, recur⟩

end OMA.S_oeis_a314287

theorem OMA.solution : type_of% @OMA.S_oeis_a314287.main :=
  OMA.S_oeis_a314287.conjecture
