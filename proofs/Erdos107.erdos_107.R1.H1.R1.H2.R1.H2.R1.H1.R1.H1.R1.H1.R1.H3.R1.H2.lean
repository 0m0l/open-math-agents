import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1

-- Credit: @fastnormal1 for the clause encoding and Lean resolution verifier.
-- solved in proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R1.H1.lean (LTS 99fadac). Not compiled here: LTS CI decides.

/-!
# A packet case by compact linear resolution

We assume a packet table on sixteen labels with the fixed values listed in `pins`,
and that the table has no cup-cap witness. These assumptions give a set of clauses
over the variables `turn a b c` (the value `h a b c`): the packet stripes, no positive
five-chain, no negative six-chain, no (4,4) witness, no (3,5) witness, and the pins.

Every clause is named by a 28-bit code and rebuilt by `premise`; `premise_sat` proves
it once for all codes. Clauses are pairs of bit masks. The certificate is a stream of
references: each derived clause is the linear resolvent of the clauses it names, and is
computed by the kernel, not stored. Derived clauses live in a binary trie. The last
derived clause must be empty.
-/

namespace CC8

abbrev Lit := Nat × Bool
abbrev Clause := List Lit

def flip (l : Lit) : Lit := (l.1, !l.2)
def Holds (v : Nat → Bool) (l : Lit) : Prop := v l.1 = l.2
def Sat (v : Nat → Bool) (c : Clause) : Prop := ∃ l ∈ c, Holds v l

abbrev P := Fin 16
abbrev Table := P → P → P → Bool

def turn (a b c : P) : Nat := 256*a.val + 16*b.val + c.val
def digit (n : Nat) : P := ⟨n%16, Nat.mod_lt _ (by decide)⟩
def value (g : Table) (n : Nat) : Bool := g (digit (n/256)) (digit (n/16)) (digit n)
def lt (x y : P) : Bool := Nat.blt x.val y.val

theorem lt_sound {x y : P} (h : lt x y = true) : x < y :=
  @Nat.le_of_ble_eq_true (x.val + 1) y.val h

theorem value_turn (g : Table) (a b c : P) : value g (turn a b c) = g a b c := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  unfold value turn
  congr 1 <;> apply Fin.ext <;> simp only [digit] <;> omega

def stripe (x y z : Nat) : List Clause :=
  [[(x,false),(y,true),(z,false)],[(x,true),(y,false),(z,true)]]

def quads (a b c d : P) : List Clause :=
  let x := turn a b c; let y := turn a b d; let z := turn a c d; let w := turn b c d
  stripe x y z ++ stripe x y w ++ stripe x z w ++ stripe y z w

def trueRow : Clause := [(0,true),(0,false)]

def pins : List Clause :=
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,true)],[(2748,true)],[(3038,false),(564,false)],[(3038,false)],[(2493,true)],[(1400,false),(1725,false)],[(1400,true)]]

def premise (code : Nat) : Clause :=
  let tag := code % 16
  let a := digit (code >>> 4)
  let b := digit (code >>> 8)
  let c := digit (code >>> 12)
  let d := digit (code >>> 16)
  let e := digit (code >>> 20)
  let f := digit (code >>> 24)
  if Nat.beq tag 15 then pins[code/16]?.getD trueRow
  else if Nat.blt tag 8 then
    (if lt a b && (lt b c && lt c d) then (quads a b c d)[tag]?.getD trueRow else trueRow)
  else if Nat.beq tag 8 then
    (if lt a b && (lt b c && (lt c d && lt d e)) then
      [(turn a b c,false),(turn b c d,false),(turn c d e,false)] else trueRow)
  else if Nat.beq tag 9 then
    (if lt a b && (lt b c && (lt c d && (lt d e && lt e f))) then
      [(turn a b c,true),(turn b c d,true),(turn c d e,true),(turn d e f,true)] else trueRow)
  else if Nat.beq tag 10 then
    (if lt a b && (lt b c && (lt c d && (lt a e && (lt e f && lt f d)))) then
      [(turn a b c,false),(turn b c d,false),(turn a e f,true),(turn e f d,true)] else trueRow)
  else if Nat.beq tag 11 then
    (if lt a b && (lt b c && (lt a d && (lt d e && (lt e f && lt f c)))) then
      [(turn a b c,false),(turn a d e,true),(turn d e f,true),(turn e f c,true)] else trueRow)
  else trueRow

theorem trueRow_sat (v) : Sat v trueRow := by
  cases h : v 0 <;> simp_all [Sat, Holds, trueRow]

theorem read_sat {v} {db : List Clause} (hm : ∀ c ∈ db, Sat v c) (i : Nat) :
    Sat v (db[i]?.getD trueRow) := by
  cases h : db[i]? with
  | none => exact trueRow_sat v
  | some c => exact hm c (List.mem_of_getElem? h)

def Packet (g : Table) : Prop := ∀ a b c d : P, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)

theorem quads_sat {g : Table} (hp : Packet g) {a b c d : P} (ab : a < b) (bc : b < c)
    (cd : c < d) : ∀ r ∈ quads a b c d, Sat (value g) r := by
  have pa := hp a b c d ab bc cd
  intro r h
  simp only [quads, stripe, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at h
  revert pa
  rcases h with h|h|h|h|h|h|h|h <;> subst r <;>
    simp only [Sat, Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, value_turn] <;>
    cases g a b c <;> cases g a b d <;> cases g a c d <;> cases g b c d <;> first | decide | simp

theorem clause_of {v : Nat → Bool} {c : Clause} (h : (∀ l ∈ c, v l.1 = !l.2) → False) :
    Sat v c := by
  refine Classical.byContradiction fun hn => h ?_
  intro l hl
  obtain ⟨i, t⟩ := l
  have hne : v i ≠ t := fun e => hn ⟨(i, t), hl, e⟩
  cases hv : v i <;> cases t <;> first | rfl | exact absurd hv hne

theorem premise_sat {g : Table} (hp : Packet g) (hg : ∀ r ∈ pins, Sat (value g) r)
    (n5 : ∀ a b c d e : P, a < b → b < c → c < d → d < e →
      ¬ (g a b c = true ∧ g b c d = true ∧ g c d e = true))
    (n6 : ∀ a b c d e f : P, a < b → b < c → c < d → d < e → e < f →
      ¬ (g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false))
    (n44 : ∀ a b x y u v : P, a < x → x < y → y < b → a < u → u < v → v < b →
      ¬ (g a x y = true ∧ g x y b = true ∧ g a u v = false ∧ g u v b = false))
    (n35 : ∀ a b x u v w : P, a < x → x < b → a < u → u < v → v < w → w < b →
      ¬ (g a x b = true ∧ g a u v = false ∧ g u v w = false ∧ g v w b = false))
    (code : Nat) : Sat (value g) (premise code) := by
  unfold premise
  dsimp only
  split
  · exact read_sat hg _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      exact read_sat (quads_sat hp (lt_sound h.1) (lt_sound h.2.1) (lt_sound h.2.2)) _
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      apply clause_of; intro hc; apply n5 _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      apply clause_of; intro hc; apply n6 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      apply clause_of; intro hc; apply n44 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5) (lt_sound h6)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      apply clause_of; intro hc; apply n35 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5) (lt_sound h6)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  exact trueRow_sat _

/-! ## Clauses as bit masks -/

/-- A clause: bit `i` of `p` is the literal `value i`, bit `i` of `q` is its negation. -/
structure Cl where
  p : Nat
  q : Nat

def CSat (g : Table) (c : Cl) : Prop :=
  ∃ i, (c.p.testBit i = true ∧ value g i = true) ∨ (c.q.testBit i = true ∧ value g i = false)

def taut : Cl := ⟨1, 1⟩

theorem taut_sat (g : Table) : CSat g taut := by
  cases h : value g 0
  · exact ⟨0, Or.inr ⟨by decide, h⟩⟩
  · exact ⟨0, Or.inl ⟨by decide, h⟩⟩

theorem tb_or (x y i : Nat) : (Nat.lor x y).testBit i = (x.testBit i || y.testBit i) :=
  Nat.testBit_or x y i

theorem tb_and (x y i : Nat) : (Nat.land x y).testBit i = (x.testBit i && y.testBit i) :=
  Nat.testBit_and x y i

theorem tb_one (u i : Nat) : (Nat.shiftLeft 1 u).testBit i = decide (u = i) := by
  show (1 <<< u).testBit i = _
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

def addLit (c : Cl) (l : Lit) : Cl :=
  cond l.2 ⟨Nat.lor c.p (Nat.shiftLeft 1 l.1), c.q⟩ ⟨c.p, Nat.lor c.q (Nat.shiftLeft 1 l.1)⟩

def ofClause : Clause → Cl
  | [] => ⟨0, 0⟩
  | l :: ls => addLit (ofClause ls) l

theorem addLit_mono {g : Table} {c : Cl} (l : Lit) (h : CSat g c) : CSat g (addLit c l) := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨x, t⟩ := l
  refine ⟨i, ?_⟩
  cases t
  · show ((c.p).testBit i = true ∧ _) ∨ ((Nat.lor c.q (Nat.shiftLeft 1 x)).testBit i = true ∧ _)
    rw [tb_or]
    rcases hi with h | h
    · exact Or.inl h
    · exact Or.inr ⟨by rw [h.1]; rfl, h.2⟩
  · show ((Nat.lor c.p (Nat.shiftLeft 1 x)).testBit i = true ∧ _) ∨ ((c.q).testBit i = true ∧ _)
    rw [tb_or]
    rcases hi with h | h
    · exact Or.inl ⟨by rw [h.1]; rfl, h.2⟩
    · exact Or.inr h

theorem addLit_hit {g : Table} (c : Cl) (l : Lit) (h : Holds (value g) l) : CSat g (addLit c l) := by
  obtain ⟨x, t⟩ := l
  refine ⟨x, ?_⟩
  unfold Holds at h
  cases t
  · show ((c.p).testBit x = true ∧ _) ∨ ((Nat.lor c.q (Nat.shiftLeft 1 x)).testBit x = true ∧ _)
    rw [tb_or, tb_one]
    exact Or.inr ⟨by simp, h⟩
  · show ((Nat.lor c.p (Nat.shiftLeft 1 x)).testBit x = true ∧ _) ∨ ((c.q).testBit x = true ∧ _)
    rw [tb_or, tb_one]
    exact Or.inl ⟨by simp, h⟩

theorem ofClause_sat {g : Table} : ∀ (cl : Clause), Sat (value g) cl → CSat g (ofClause cl) := by
  intro cl
  induction cl with
  | nil => intro h; obtain ⟨_, hl, _⟩ := h; exact absurd hl List.not_mem_nil
  | cons l ls ih =>
    intro h
    obtain ⟨x, hx, hv⟩ := h
    show CSat g (addLit (ofClause ls) l)
    rcases List.mem_cons.mp hx with e | hx'
    · subst e; exact addLit_hit _ _ hv
    · exact addLit_mono l (ih ⟨x, hx', hv⟩)

/-! ## Resolution on masks -/

theorem pow2_of_and_pred : ∀ R : Nat, R ≠ 0 → R &&& (R - 1) = 0 → ∃ u, R = 2 ^ u := by
  intro R
  induction R using Nat.strongRecOn with
  | ind R ih =>
    intro h0 h
    rcases Nat.mod_two_eq_zero_or_one R with hk | hk
    · have hR : R = 2 * (R / 2) := by omega
      have hk0 : R / 2 ≠ 0 := by omega
      have : (R / 2) &&& (R / 2 - 1) = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have := congrArg (fun x => x.testBit (i + 1)) h
        simp only [Nat.testBit_and, Nat.zero_testBit] at this ⊢
        rw [Nat.testBit_succ, Nat.testBit_succ] at this
        rwa [show (R - 1) / 2 = R / 2 - 1 by omega] at this
      obtain ⟨u, hu⟩ := ih (R / 2) (by omega) hk0 this
      exact ⟨u + 1, by rw [hR, hu, Nat.pow_succ]; omega⟩
    · have : R / 2 = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have := congrArg (fun x => x.testBit (i + 1)) h
        simp only [Nat.testBit_and, Nat.zero_testBit] at this ⊢
        rw [Nat.testBit_succ, Nat.testBit_succ] at this
        rw [show (R - 1) / 2 = R / 2 by omega] at this
        simpa using this
      exact ⟨0, by omega⟩

/-- the lowest set bit -/
def low (c : Nat) : Nat := Nat.xor c (Nat.land c (Nat.sub c 1))
/-- `x` is a power of two inside `c` -/
def single (c x : Nat) : Bool :=
  Nat.beq (Nat.land x (Nat.sub x 1)) 0 && (!Nat.beq x 0 && Nat.beq (Nat.land c x) x)
/-- `a` without the bits of `x` -/
def drop (a x : Nat) : Nat := Nat.xor a (Nat.land a x)

theorem tb_drop (a x i : Nat) : (drop a x).testBit i = (a.testBit i && !x.testBit i) := by
  show (a ^^^ (a &&& x)).testBit i = _
  simp only [Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases x.testBit i <;> rfl

theorem single_bit {c x : Nat} (h : single c x = true) : ∃ u, x = 2 ^ u ∧ c.testBit u = true := by
  unfold single at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hx0 : x ≠ 0 := fun e => by rw [e] at h2; exact absurd h2 (by decide)
  obtain ⟨u, hu⟩ := pow2_of_and_pred x hx0 (Nat.eq_of_beq_eq_true h1)
  refine ⟨u, hu, ?_⟩
  have h3' : Nat.land c x = x := Nat.eq_of_beq_eq_true h3
  have := congrArg (fun y => y.testBit u) h3'
  simp only [tb_and, hu, Nat.testBit_two_pow_self, Bool.and_true] at this
  exact this

/-- resolve on a variable that is positive in the first clause and negative in the second -/
theorem resolve_core {g : Table} {ap aq bp bq u : Nat} (_hau : ap.testBit u = true)
    (_hbu : bq.testBit u = true) (ha : CSat g ⟨ap, aq⟩) (hb : CSat g ⟨bp, bq⟩) :
    CSat g ⟨Nat.lor (drop ap (2 ^ u)) bp, Nat.lor aq (drop bq (2 ^ u))⟩ := by
  cases hv : value g u
  · obtain ⟨i, h | h⟩ := ha
    · have hi : u ≠ i := fun e => by subst e; rw [hv] at h; exact Bool.false_ne_true h.2
      refine ⟨i, Or.inl ⟨?_, h.2⟩⟩
      show (Nat.lor (drop ap (2 ^ u)) bp).testBit i = true
      rw [tb_or, tb_drop, Nat.testBit_two_pow, h.1]; simp [hi]
    · refine ⟨i, Or.inr ⟨?_, h.2⟩⟩
      show (Nat.lor aq (drop bq (2 ^ u))).testBit i = true
      rw [tb_or, h.1]; rfl
  · obtain ⟨i, h | h⟩ := hb
    · refine ⟨i, Or.inl ⟨?_, h.2⟩⟩
      show (Nat.lor (drop ap (2 ^ u)) bp).testBit i = true
      rw [tb_or, h.1, Bool.or_true]
    · have hi : u ≠ i := fun e => by subst e; rw [hv] at h; exact Bool.false_ne_true h.2.symm
      refine ⟨i, Or.inr ⟨?_, h.2⟩⟩
      show (Nat.lor aq (drop bq (2 ^ u))).testBit i = true
      rw [tb_or, tb_drop, Nat.testBit_two_pow, h.1]; simp [hi]

/-- Linear resolution step: the first clash, positive in `a` first. No clash keeps `a`. -/
-- The first test reads all four masks, so the kernel evaluates them here and no chain of
-- unevaluated clauses builds up.
def resolve (a b : Cl) : Cl :=
  let c1 := Nat.land a.p b.q
  let c2 := Nat.land a.q b.p
  cond (Nat.beq (Nat.lor c1 c2) 0) a
    (cond (Nat.beq c1 0)
      (let x := low c2
       cond (single c2 x) ⟨Nat.lor (drop b.p x) a.p, Nat.lor b.q (drop a.q x)⟩ taut)
      (let x := low c1
       cond (single c1 x) ⟨Nat.lor (drop a.p x) b.p, Nat.lor a.q (drop b.q x)⟩ taut))

theorem resolve_sound {g : Table} {a b : Cl} (ha : CSat g a) (hb : CSat g b) :
    CSat g (resolve a b) := by
  obtain ⟨ap, aq⟩ := a
  obtain ⟨bp, bq⟩ := b
  unfold resolve
  dsimp only
  cases Nat.beq (Nat.lor (Nat.land ap bq) (Nat.land aq bp)) 0
  case true => exact ha
  cases Nat.beq (Nat.land ap bq) 0
  · cases hs : single (Nat.land ap bq) (low (Nat.land ap bq))
    · exact taut_sat g
    · obtain ⟨u, hu, hcu⟩ := single_bit hs
      show CSat g ⟨Nat.lor (drop ap (low (Nat.land ap bq))) bp, Nat.lor aq (drop bq (low (Nat.land ap bq)))⟩
      rw [hu]
      rw [tb_and] at hcu
      simp only [Bool.and_eq_true] at hcu
      exact resolve_core hcu.1 hcu.2 ha hb
  · cases hs : single (Nat.land aq bp) (low (Nat.land aq bp))
    · exact taut_sat g
    · obtain ⟨u, hu, hcu⟩ := single_bit hs
      show CSat g ⟨Nat.lor (drop bp (low (Nat.land aq bp))) ap, Nat.lor bq (drop aq (low (Nat.land aq bp)))⟩
      rw [hu]
      rw [tb_and] at hcu
      simp only [Bool.and_eq_true] at hcu
      exact resolve_core hcu.2 hcu.1 hb ha

/-! ## The clause database: a binary trie keyed by `index + 2 ^ D` -/

inductive DB where
  | e : DB
  | n : Cl → DB → DB → DB

def DB.get : DB → Nat → Cl
  | .e, _ => taut
  | .n v l r, k => cond (Nat.beq k 1) v
      (cond (Nat.beq (Nat.land k 1) 0) (DB.get l (Nat.shiftRight k 1)) (DB.get r (Nat.shiftRight k 1)))

/-- A node whose new left (right) child is evaluated before the node is built: the trie never
holds a chain of pending updates. -/
def DB.nl (v : Cl) (l r : DB) : DB :=
  match l with
  | .e => .n v .e r
  | .n a b c => .n v (.n a b c) r

def DB.nr (v : Cl) (l r : DB) : DB :=
  match r with
  | .e => .n v l .e
  | .n a b c => .n v l (.n a b c)

def DB.set : Nat → DB → Nat → Cl → DB
  | 0, t, _, _ => t
  | f + 1, .e, k, x => cond (Nat.beq k 1) (.n x .e .e)
      (cond (Nat.beq (Nat.land k 1) 0) (DB.nl taut (DB.set f .e (Nat.shiftRight k 1) x) .e)
        (DB.nr taut .e (DB.set f .e (Nat.shiftRight k 1) x)))
  | f + 1, .n v l r, k, x => cond (Nat.beq k 1) (.n x l r)
      (cond (Nat.beq (Nat.land k 1) 0) (DB.nl v (DB.set f l (Nat.shiftRight k 1) x) r)
        (DB.nr v l (DB.set f r (Nat.shiftRight k 1) x)))

def Good (g : Table) : DB → Prop
  | .e => True
  | .n v l r => CSat g v ∧ Good g l ∧ Good g r

theorem get_sat {g : Table} : ∀ (t : DB) (k : Nat), Good g t → CSat g (t.get k)
  | .e, _, _ => taut_sat g
  | .n v l r, k, h => by
    have h' : CSat g v ∧ Good g l ∧ Good g r := h
    unfold DB.get
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact get_sat r _ h'.2.2
      · exact get_sat l _ h'.2.1
    · exact h'.1

theorem nl_good {g : Table} {v : Cl} {l r : DB} (hv : CSat g v) (hl : Good g l) (hr : Good g r) :
    Good g (DB.nl v l r) := by
  cases l with
  | e => exact ⟨hv, trivial, hr⟩
  | n a b c => exact ⟨hv, hl, hr⟩

theorem nr_good {g : Table} {v : Cl} {l r : DB} (hv : CSat g v) (hl : Good g l) (hr : Good g r) :
    Good g (DB.nr v l r) := by
  cases r with
  | e => exact ⟨hv, hl, trivial⟩
  | n a b c => exact ⟨hv, hl, hr⟩

theorem set_good {g : Table} {x : Cl} (hx : CSat g x) :
    ∀ (f : Nat) (t : DB) (k : Nat), Good g t → Good g (DB.set f t k x)
  | 0, t, _, ht => ht
  | f + 1, .e, k, _ => by
    unfold DB.set
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact nr_good (taut_sat g) trivial (set_good hx f .e _ trivial)
      · exact nl_good (taut_sat g) (set_good hx f .e _ trivial) trivial
    · exact (⟨hx, trivial, trivial⟩ : CSat g x ∧ True ∧ True)
  | f + 1, .n v l r, k, h => by
    have h' : CSat g v ∧ Good g l ∧ Good g r := h
    unfold DB.set
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact nr_good h'.1 h'.2.1 (set_good hx f r _ h'.2.2)
      · exact nl_good h'.1 (set_good hx f l _ h'.2.1) h'.2.2
    · exact (⟨hx, h'.2.1, h'.2.2⟩ : CSat g x ∧ Good g l ∧ Good g r)

/-! ## The certificate stream

A block is a number whose top set bit marks its end. Tokens are read low bits first, as groups of six
bits: five value bits and a continuation bit. Token 0 ends a derived clause, token 1 is a new premise
whose 28-bit code follows, token `v + 1` refers to the entry `v` places back. -/

def rdv : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, s, v, _ => (v, s)
  | f + 1, s, v, sh =>
    cond (Nat.beq (Nat.land s 32) 0)
      (Nat.lor v (Nat.shiftLeft (Nat.land s 31) sh), Nat.shiftRight s 6)
      (rdv f (Nat.shiftRight s 6) (Nat.lor v (Nat.shiftLeft (Nat.land s 31) sh)) (sh + 5))

-- The test on the resolvent makes the kernel evaluate it at once (a tautology is replaced by `taut`).
def join (acc : Option Cl) (c : Cl) : Option Cl :=
  match acc with
  | none => some c
  | some a =>
    let r := resolve a c
    cond (Nat.beq (Nat.land r.p r.q) 0) (some r) (some taut)

def KEY : Nat := 262144

structure St where
  db : DB
  n : Nat
  acc : Option Cl
  last : Cl

def St.ok (g : Table) (t : St) : Prop :=
  Good g t.db ∧ (∀ c, t.acc = some c → CSat g c) ∧ CSat g t.last

/-- The tokens of one block. -/
def inner : Nat → St → Nat → St
  | 0, t, _ => t
  | f + 1, t, s =>
    cond (Nat.beq s 1) t
      (match rdv 8 s 0 0 with
       | (v, s') =>
         cond (Nat.beq v 0)
           (match t.acc with
            | none => inner f t s'
            | some c => inner f ⟨DB.set 20 t.db (Nat.add t.n KEY) c, t.n + 1, none, c⟩ s')
           (cond (Nat.beq v 1)
             (let c := ofClause (premise (Nat.land s' 268435455))
              inner f ⟨DB.set 20 t.db (Nat.add t.n KEY) c, t.n + 1, join t.acc c, t.last⟩
                (Nat.shiftRight s' 28))
             (inner f ⟨t.db, t.n, join t.acc (DB.get t.db (Nat.add (Nat.sub t.n (Nat.sub v 1)) KEY)),
               t.last⟩ s')))

/-- All blocks. The test on the counter makes the kernel finish a block before the next one. -/
def outer (blk : Nat → Nat) (NB F : Nat) : Nat → Nat → St → St
  | 0, _, t => t
  | f + 1, j, t =>
    cond (Nat.blt j NB)
      (let t' := inner F t (blk j)
       cond (Nat.beq t'.n 0) (outer blk NB F f (j + 1) t') (outer blk NB F f (j + 1) t'))
      t

theorem join_sat {g : Table} {acc : Option Cl} {x : Cl} (ha : ∀ c, acc = some c → CSat g c)
    (hx : CSat g x) : ∀ c, join acc x = some c → CSat g c := by
  intro c h
  cases acc with
  | none => simp only [join, Option.some.injEq] at h; subst h; exact hx
  | some a =>
    simp only [join] at h
    cases hb : Nat.beq (Nat.land (resolve a x).p (resolve a x).q) 0
    · rw [hb] at h; simp only [cond_false, Option.some.injEq] at h; subst h; exact taut_sat g
    · rw [hb] at h; simp only [cond_true, Option.some.injEq] at h; subst h
      exact resolve_sound (ha a rfl) hx

theorem inner_ok {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) :
    ∀ f t s, St.ok g t → St.ok g (inner f t s) := by
  intro f
  induction f with
  | zero => intro t s h; exact h
  | succ f ih =>
    intro t s ht
    obtain ⟨hdb, hacc, hlast⟩ := ht
    rw [inner]
    cases Nat.beq s 1
    · simp only [cond_false]
      generalize rdv 8 s 0 0 = r
      obtain ⟨v, s'⟩ := r
      dsimp only
      cases Nat.beq v 0
      · cases Nat.beq v 1
        · exact ih _ _ ⟨hdb, join_sat hacc (get_sat t.db _ hdb), hlast⟩
        · have hc := ofClause_sat _ (hprem (Nat.land s' 268435455))
          exact ih _ _ ⟨set_good hc _ _ _ hdb, join_sat hacc hc, hlast⟩
      · cases ha : t.acc with
        | none => exact ih _ _ ⟨hdb, hacc, hlast⟩
        | some c =>
          exact ih _ _ ⟨set_good (hacc c ha) _ _ _ hdb, (fun _ h => by cases h), hacc c ha⟩
    · exact ⟨hdb, hacc, hlast⟩

theorem outer_ok {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) (blk : Nat → Nat)
    (NB F : Nat) : ∀ f j t, St.ok g t → St.ok g (outer blk NB F f j t) := by
  intro f
  induction f with
  | zero => intro j t h; exact h
  | succ f ih =>
    intro j t ht
    rw [outer]
    cases Nat.blt j NB
    · exact ht
    · simp only [cond_true]
      have h' := inner_ok hprem F t (blk j) ht
      cases Nat.beq (inner F t (blk j)).n 0
      · exact ih _ _ h'
      · exact ih _ _ h'

def empty (c : Cl) : Bool := match c with
  | ⟨p, q⟩ => Nat.beq p 0 && Nat.beq q 0

def start : St := ⟨.e, 0, none, taut⟩

theorem refute {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) (blk : Nat → Nat)
    (NB F G : Nat) (h : empty (outer blk NB F G 0 start).last = true) : False := by
  have hs := (outer_ok hprem blk NB F G 0 start ⟨trivial, (fun _ h => by cases h), taut_sat g⟩).2.2
  generalize (outer blk NB F G 0 start).last = r at h hs
  obtain ⟨p, q⟩ := r
  simp only [empty, Bool.and_eq_true] at h
  have hp : p = 0 := Nat.eq_of_beq_eq_true h.1
  have hq : q = 0 := Nat.eq_of_beq_eq_true h.2
  subst hp hq
  obtain ⟨i, hi | hi⟩ := hs <;> simp at hi

end CC8

namespace CC8

def blk : Nat → Nat
  | 0 => 0x10f11630f21721b20cb743804329d0e010c87438045c90cad86c100b9643043c46f88a85cc021d09010874208046fc36e50e015c5f8032a1481942b60b047a4025c84c1729641a04029d50411effed641907297592c11e172a4a810ca9538041e14ca586c11c8dc6cc7ac7b05ebb6fd92c175db43a040227ca9d64b0616a50a81072752961b045d9d6a5928175a943a07fb2a5a4122e0eca538054ea50a81007f05dc7f45bc78c7f930054323040150c94100432130401d4c8410fd1fe0fe16e007532504021d49010ad0ff1300ae12e0087534045844c06fc79e9ed95281138729651a047a06f032e9ca01432510b07fb5946411e30cb9548072a7596c1951b60b05caa5468101950c8641432761b065ed952810a974380401321a50bf83c972a0401e21e31e413f1e51371ab1e600875420661eddac1b987629042dc250842010842108043907943944d42a615201fedb769041d88420100cb942041c83d43d03cffb6d8a41985b62b0436dd5201fed62190402ea51c194b632a06612d8ac1a94b62b0421484201752b61b040358c9410a98438043aa6120194c752a050e1d4a8100a4324042a50ca0104321080692d94e81146df1d758ec1975b63b041a42a5d5201003fc3dc03fb70011770e900edcb607b2fd96c194cb53a0400a32108054dc84281a3c972a041d400f617c16217d06b0a00a1752960b042842a1d4a01003cc5e44fc5e802a1d501a8c975a041ec1f01f43ec00a85218042a148201527431a0549cc4281f64310904016d16e0ea1700e217100b74350402e61c410720e300b74310772e1da4100edb650428ffb6d82410a1fedb43904032e1481974b63b05d0ad86c100dcb430616d8ca81852b61b042a5d0a0185cb42a07fb58ca41a9edc7a05086d82c1c74d63b0429484201a5c742a0400b413a0ac12013b0edca4805c096321805371d0adedb632905d52d8ec1754963b04032e5d81a8cb75a0436e5d6012c098cb75a06616d92c1754b62b0439000a421080551c84281a4c972a065cad86c100290c86010543218069325ce81854963b065ced8ac10a854180551cc8681001e84803984843b7296010edca88043b72ea0100dcb93041c6a32e5e81a5cb94a04036e59010a875380650ed8ac10740a0a5c943a04294c8601003c43cc3d01983d4321d5201087542804021d51010c97548043eea620100432120432a6160100cba96041861f2e5a810e1fedb61907fb6d8e41fedb6590402e584c10b0a97b65b042b832a5ce010b30af732961b042e5d0a586c10f50ca74280402614cc10b1a74b63b04021d4d810ed5421cc8201f653209054cad86c10ed742807b6fd96c174db53a0400b70b806d1c2f41a82a400b60b70750872108042ec1d8025c844107602a2d95281654210906a0ed8ac106f0000001fc10b00ca7528043b5d4a01000009f07b7ee9e81fedb649069d6d92c10029429829c000013c10a706d0a80db96480402d909410a90aa00b962307eea50a41fba9439041982b002550c41f642109042b58759421a054e508681975b64b0421d442010c875180421d4c601c8db97a05d4e58ac1759643a043b721601085321807d90c824185ca93a05464c8281a93b62b04006d06e06f0700710620ca9428041c8c85ca94a041c81cea5ad8ac1421960b0421508601075078754962b0421d50e01543962b05252a56d8ac1f652109050e5486810018c19020c84201439210a0419e0f2a4a81a92b61b04079ff643219052063ba9f64b04f01969b70000023c17036e58601542961b05d7802e594c10ca95480418402a5d501ba9f65b07eea54e410ca974807d9508641009753306a6d952817832a50e01f653219050ca586c1749653a0421d0ca0100029d50c1542761b040329d5010ca5428040000000f04000007c1000003f04000017c100000af0432a4c6010ca9608040261d8c10cba98807eea4c241a9b653a06ea7d8ec1a96b63b07eea5da41653210907d8c842410ca97580421d4ca01759632a04025d4c41087521806a56d8ec1521930b0432a54a01
  | 1 => 0x12b832c184c0284726a1e426b0a2202a60ca0100cb98206632d0e8198b643a043e8c94033f2bb361362069c97d64b04990ad43b72620100dcb670661f192c100dc64304033833933a2b533b2ad32133c06c16206223f2602b006d23d0edca78048f4036e59812611f02702722b006c00cba5204032a5c4168036590c127006b12006c54ca85b42c45ac4901b8bb83801c4ae86f83b25d6010620a50a853280462f7a5b643a0616590e814c36e616010a98528047d42a4800cb0aa4bd436e50a01ec9f64b041c002e50cc185c943a0697250a812b51ef194a1d06810c87418043b214a01fec876904032332607eecfb98a0721f592c10bc009f0c889d0ba0c8c7c489868089c8a08ac6a65d4c86412ab0ff0a22e41e60b900a532406972d0e8100becbf09e0bf89c0b90bfcf222223273406d09d510f2060876b64b041c21ed90e8107a0a87328041e088402f72f80a02f92742fa26c2e02fb2ca1211fe2ff1ff26f308a80261d0c11e61af2211b0230270302fc1e1200b974504c232341c402e5904106e481c802ea5dc127a0a01390db9838041f49b4c8950a97538060ca586c10a10a0403d0289b0a3095003b83bc1a058019c58419819002ee2ef0772f026b2f12632b72f20f800c9875047d0bd47d4994032e61811bc1a51f72281a62262660cb87580432dd9601227876b60b042da1dad86c112e2bf1220b90db743804184325d0e010731a4a97b64b0419c2d002ea5c01974b61b041843ecca1d068123027d0ca8328046f08f09a036a5ca010ca9728042a5d4a010c97538048fed643904a882ec2e2e5fd92c1a8db43a07b6bee6c1ecafb9b043b6a160106a0b7404a0f12938c01f2b922b2ba0a97658048b402e5d94100b9763045b07b48b42843e402dd90c17aa2d90e8145d6d90e810a96438054c9d86c10603e16a5ce81cadb75a042c01acc9d906810eca52805d0fb0a152a741a0729f592c100a9caa09c01bb72a1da41987b64b042a1d0e01007321760b065ed90e810c973280401fc2a21f42682a30631711c6987dc19d50c842416432109046a04dc7dc8e01ac8a8ab832dd4e01321540b05d52d82c1009e800000bc127a27b1ed26127c65a6dc16a78184288a807c1f0db7658041884c06886c47c432a1d60100b7613046c818c9b06d41981f250ad86c122f0097541049b6a56d92c14aa1ed92c187a964a0432ea16011c1cc3b29d601081ec6f018c1941981b001e223627175a942a047901ac4945dc79bfb590a4165d6590a81009ac7989b06f88c89b418c4ec3a89c47845d068c78c69965c9801908f89eaa52d86c11f522d22eecfba8a07b2fd92c10620ec8758041887c06e47cdd4a506c185cb43a042d00214c9010098898c6f89906d88a89941ac02e61d410db97380436e5ca0100db9740436e5d20112ecadb97a0458898c6cf2b6e628100dcb73065d0c8641
  | 2 => 0x108b90dc0bc4ae51e5c32f32b16128042f3380d00f3135952b61b044a4ad839804644653e13b942d46800943200403fb71014693ba0db9328042d4be8df002e58c410edc97804b2b12b0327781804e4c8f25358ec1010f50f90fcee9180ec909918400c841411ee00a98560418828c02dd4d4122100dcb9105180ec4cf8bcceccdd0d8c5c55732b60b04a48ca82b002e5d5c1a5c974a04325d4a012f2521760b0402dd494142c0a9521804b85c86d82c11e195b632a051110fd418720900eb10c8e90fe10cccd8cdce9cce8ba4da8a2cc2ac1f2338721960b04ae02a1c860143f759432a050ed0edbf63b07b7ee628187db32a043b61d60100e90df0fc10ace0b42a837f2e03322e136227000b960304c86d82c100b963305486582c14372b2859632a06165cca81859432a04b910bf25f58ec1ecbf63b06e53d8ec10ec85cb32a043f25d6d8ac13a91b73a600fe8fecff0ddcff4dbcf8cff8010c85412234c03fb6cc10e13ff2ff27942032037000fdb65041b0ac0c88ac4dc4cc8cc7f5908641fd6431904aac5d458c7b078d112e97b642a06a6d90e810fa0fb06a2390764108045a0f0a9732804021cc8810097320046e44ac2b832a4ca010680b0ca9db7b0436e60a010bf2f2829741a042f4032ea081072a8b642a044e82a0842013f916b16e3a316f00216b3ad6403e63e73e83633e933b3af3ea0af3ed2ed2673ee2ee33e69b0b136032132232027c0f41340b400b7633043f828dc22b13700764300488002a5d8413212836dd4e011350f7261da41481841f42cc1f01a5c2e71ac06079f00f88cf4f8cea42943b7256012e62e72b300cb9520402a6150195b643a042a54ca0100ee8ef0cdcef4cbcef802e1d48100b87500452bf3302703322f285b643a044a01bc1b8d84014c8441081ec194aac1e01bc1d4019e07100ed0ed8cc4edcca4df4ee0b94dbcb9801950cc11bd2ba2bb32b2ec005421304bb8bb0bbc89150ad86c13a8228288941901c41d98c9d643a05506c51300ebcec0ec4cb0ec8c90de0ecc6ac6e41e0ed8ad88c0edcadcc9c9b8036d9141fec9769041c0032e5c812b72662e82e61f506a262976b61b042e43e4ba05e098c797fb2dda413a10641741e60087432043b250e01741b60b069d2d86c126400a976304b8c7e4b9ffb29da410eca9880772a5da412a72a80a74019c3b2616017a165d0a81859743a05b1f01cca5d46811c02dd44c1338fedb5190550ed8ac1c9db54a04026a0fe0690ec0101ea329541a04025d4881c95d64b043b254a0100dccdd0dd4ddc032e600113f17c98cb74a06e61d8641984b61b0662d952813c8b069cd329328410a04294c82010bf538742a043c02a614e01754b61b048f8ca15068100da4b90ca5d06810a50ec9328044c9db43a0452403652e0366
  | 3 => 0x156e4be47f87ca96a04ea5280ffd2fd1fc58aa5ad86c10f83b652f0875208047b91d50c83e93e6ea508641784814a50c681174a93b61b054a4c42813f2431b60b04ce836d0ca01014f14f92e54fd2c54955815c0eb458d188c4635644644b43220f63a03f54674774760054324040210c90113743a56c4293fe46b0875408041988dd3903b2152010edc84806132e4e81932b61b05d6a4ca81ca9d63b05480cb1524842814f6014cd2b94d12993e94d4021d48812f500cba86044905f94dd29c9951840215090143946946820a46b75ca94a0538938d1b83b71d6012b94bac7db94a052d831d0ca010c87428061d2d8ec1014a52914a91f13c14acbb10b4ac83f10b94bd0bd1fcbb4036ea5414314614a04602f4a94b63b0518919919c54a02ba3272b232985cb94a0403b2a1014b12bfc8dba7a0405240cba75805190acd3e4c90ac404ff5215224e83f100a876305498622c0e5a75b63b05ccad86c10c1ac8fcde94b0db82bcfc8becdb402e5d1c10b52a83b92fb3bd2ad3b82ab4f4013e93ed3f03e84a9484dac5e4db05e11c05dc04f94fa4fb4fc4fd2294a352a23d52052100ba975048d04b058c2b51805b025d0ca011750ca984804da0f929d2d4ec117248329d5201436338a75b61b04ec50a5d4681c9db74a043b250a01013bd3c13c51b13c91912e13cc499c12f0b70f60a14f63704f746742042142206b3a842b42a4293381ed4e8ca8db7b04fdea1ed8ac13aa3b8009754004198365d52013ff369fed97690403725d4113d601a83b255201502d884201333c95d62b0425484201337849752a043328849753a044cc1c10d074b5365010fd3950dd3982a402dd4c413253e8439fedb53904de8fe80372d4c1753b61b044baa32d528198db54a0402a109010a84208043b660a010f2425310a060a5cc681731b60b0404b54b74324b842a4b90ec4703e73e844ccffb6dd6413bb4bc42c4ad46ea5d0e4127b36c3ef3ee36d2322aa5ed8ec1849732a05389d4ed82c1421530b0425d0860162a32dd281a8c754a05d2d8ca8132736f008cd2e0025d940100654350573f95404a74a94aa3fc4ab00975450454ae3fe0a8754804f80f872a1d82413213e22234b50b44b297b653a0404a24a34a43f74a60e23f04a93fa3bd3bc2ff37d975b61b052c850ec9848042a610a010f3428751a04de0dd8047d22647f4a03f24664a10652390a4482d1294fd4ed8cd8ee4edcee91a4eecf94833fc97d65b04abffb594a41ed654390509d94681849652a04fa42a10860100fccfacdc2a325d2812f636d0a843280610a586c1849653a043b210a0146784cb53a04bc803ec4723e443847300b75450429560753e63273793e83a93a82b70b64328041a8cecd8c6c80150c8810a54328042150ca010954328051eaa16d92c133d0f4308bc1508420136c3253711f4
  | 4 => 0x16244664e21633301ab1f40fe0c85218054dd4017c97d15bd7d559d7d93e091f923a13f00dca91057e55a48946ecbfc02e1d8c14a94aa52b52c56a5c7b0690dbccd4880fbc5b91a57fbfb594e4162042446c0f333246d1bd1bc1a24bd606f83d469991e00ca8218057f47c8790cd8cdea36cca813373a085a974a04d952a429d0ca0100dcd59d7b54fd6cd7b8eb8ebd3c0dd47c5588dd0ec128d3d529149549913c79479d6d8da52193f13f43dd78d7897e17ec4ec3b84f032e9d201087421805d258ca8174a932a052a82d005625e853a5ae5e94b74eb3704ec4ed53d3ab47e4f047f52053f1e24b31793b317c32a10f90f9d0f8fa438ce855c15cc38a50ed82c1215430a057dd7d42c129c2c4053f5e55375ab5e60e33750ca7328043846814fc6f94e4f961729d2814fa87a963a055b69ced86c10c87318055a003655be5395bf5315a55e037e3a04ae1e322400321030578d4ccd953991d53d93dc02dd80c11b51b61b7339321960b045e47b01c578d6e179d7a97b17b97c06dd7b469d7ac6b802e1c9c15e70b4821b60b046b5d76cca81192905b55b1593236cca815600ec821804321cca0136da87b63b0405265b50ed7548042f54a14a53ac2d005b152c5b25245785b31f80fc1b61770e15b75274b533a4684ba4ea3f84e94eb52957b4ec1632f40b160321d4e015385bf1f920ea51bd08001d509410087526052fd3e9694b3f00cdbcdc4dc8884ef16913b4efd6893b9d2a54e8157a3e04bb016a96acccd6b16b53fd6b802e5d4c100b9755046bd6bd6c14803d40150c8012f44604614e24e14e35734641274e557846952f12f4653bd3bacadb74a04eed0aa546810eca42804ea0bb42a5952012d5d405a25a44ff5a556b4ea0694a95aa4aa4e04bb56e0e5d2d4ec10d5c804fd4f556936552b42157806a576131422013f168968c3fd2951e8ca1d4681dca97590612a5ca812bc283b2a1201a8b653a04b8d5c2e5fd96c1015e15e93d55ed3b55855f05fc7815ad1f91fd6812813c10c528d0c92cd2c93c92d45d56b4fd42ec4b0ceccf5d33e2bd3ea852961b053b4e90321d4a0107a4e42745213a700ba87705ca58c6813682717832ea1201fed6319054d8b06037172a931a04fa854604a34a40ced612a4ca815dc6c04ec57253853a4b04764773a333f00b9535042dc6013a95c14d84911d11d41aa50ed86c100b943504150c4201931b60b04056856a56b4bd56c4a057f53500c875406132a4a81
  | 5 => 0x45b405fc6686a346163567e62d62a43b0ed4390ee019f99fda817eda854d074e927a6a55a56a63b626b4663ac3fd617e4d8d413276dd68127d2ad3fe0ab52c2f93b92f156e1a71b65a35e1549732a04ac0be8be56f82f4c635019ed9f19f57e19f99fc02e5cd414ae5cc864152f0f10db752806e5fd8ec127357e67fb93210904eb898d0f80372ccc11e43da94ce8b3be27742818337552243152427a6230e1c87d63b04384d019d57c15e41fcbc4fa0584fb080a954a932a054bc29d4d18ad085d82c1019c19c59c97b59ccc8559402e615415d5d99dc89802ea55c1436a54b63b04bd43b2952015723e1019ad9b17a18d01c0cf8032614812ea67153c0725f82be0b80b63eb3680b7973b60b04861cc2810199d9a0fc19a57919a98c0a9cdf94ec32dd4a0156d56e2a80ad2aa2332a92352370680199599d7899a16e98b99a4ab41a4184a56c4e656d5bd00b876504ca52a4c913f95fd68002e180c12c8fcc86182c132198b653a059bd9c86c88614c2810a9821806632cca8198b632a049819b0063d63e5b963f5b16256601a90606098d58d9915916d1090c8403b725013c7f47c9280bed28d3d13d55d92915d55dc032e5c015cd528985b63b0528c185299756b4aa5240d2ad9a8880b4b617c4fd37c3a92d8ca811a71a35304ce018e56d18e96b18815fc032e908100b5435054f12d98f54f450d1f52b52dd4b58ad89e52d94e816284ad018d6632d52814b5252ac05ae5a64aca4cb53a052c58992c8062f6306315ac6325a45f86331f626f00ca980055cd5814d58d94d96983b7252012ed4e75685674aa1703700853108045ec5dc7169428731a0402a611010fa9848051a02a508601a9fdc7a051f528c06281a81650189989d6898a15e97b98a51949b8922c52c52d57d1b82ea2671e74be4bf56046e53f57f00ca98204b909e53e80372a54137f4f85285fc2672f70ea98580538d3887c7b58c86410d3a46ed2d52fc0321d4014e90f54e7015f15d18b87ee572cca8147f221017f57f97fd5e95c97998848f49985a8890a62457500987570402a614812ee2b246053227b4b55365754edfb9876904dda61ed8ec1008753206152d8ec126b3605f01be0543208046b03b2a16014b21be1e02fe4fa128017d17d97dd5a56f57e04987ec8f01997f15b0dfcb1434ff4ae52f52e53056e0f73226c9c87bcdcc9c5c2275fe6226250f847156a121
  | 6 => 0x15f23fd3fe132528731a0407296f14344665e500b964604aed9912d1c80fa928cfd8fe825785b55b75b83fc5b91ea00c9c6c3fb250e415ed3ff01c91c95c99c9d9e5bb5ca080e032b06972b72c67c5645bd62f67e63f56d63e0a42b84f22736a466156a4696643630ad2dcddce441c4c04a84e615258ac12bd091817801b04e52d91f006eb5f41fc01c8dc919d9ba9c958e0032a5d017300bc06567800cba76045dd8a98e42e87918f148006fe7217225224a906f5204af2214b01ff6f737b16d66213e13d660705856ecae1a5bc01bf5bf9bfd9e9c819c9b99c84021d51810b83230617237246742b36f562763756563607c2f926b67c6394a856263c56747133b0a50d7ad1bd7b9cb25ced86c14385b80a24c1916f479c60ca1e55b94ff214fc901be9bedb8d1d538508c48806f94a26766fc66e6e26fd4a41eb3294655bb4be6711fc42f00b9733045c11958cd5858c90c7fb6dce415752f44d9dd1b0f2ae1b236dd6814fa3731e054a963a04032a10816ee84a962a054dc06f26f36676bb6f64690a74a5199a92e0794ab16ad8b56a158e1dad8ec152a731a0509d8c681ca7d63b045f406ed6ee6626b66f107c754932b05bcd9906e96f8dad69589d6c152a5ca8197b632a0400c85328046c432a152011e585a963a053a806e56626e86e90fa4703ff4774b7ba87609044cd9c9521cca81087310807236dd28127b431760b043210c6010b5a84b63b0432a10a0101af1af5af98e5afd8c5a95b801e0b8d36e353d6e46345755e75255f757663670ae4adc02dd88c12c9bcbdc489484cc801d8c8013ff0635250742a76ec547632a056acf3e72b8a75b62b0439959d6a56f8426f67100754330419d9bd5d036dd0a01215e0894043e6b76326b862a67e2745a722d0db632806172dd2816bb62d1b90db965806a6d8ca8147f4ff0e16a592811ff6e00e54b456d4630e642901abdac1ac5ac8afd0c1ad9adccb8dc999032a486016a71aa743b60b048650c28101aadab1ab59d0df8cadac82cc1bcbfc1b50b019018c06aa6ab6276ad5ff6736ae321640b06d8c84241006321505ad8c85942c10622ad0ec6ad5ad5ae5feedb6409049efb6d942410064322054f16b94f51c4fa3b58c424100b9761049f89f03a139c3a5080b8044ec289851895cc4e55c08dc8e022734685ab5a601a897f5a8d9a5a916990ad5c91989d43a1aa05f020bf16e
  | 7 => 0x54e1086816680a953180654ed8ac16b6a5c743a052af1d358ac143b620a07fb58824101bfdbdcf9198188d0e0f8c014c84810532108040190c94136e66572395cb42a054e4077d77e77f6fa7a06f27667a1744e490e206c3a47a46a45fe7a56a56f54fe3ad798d9aa1bddae17998ddadcfc6ea5d864138de52e0ad9788fcca997a179c500cb75205ddc9c033bf46f6b23fb4cfe8eeda80ef4efa572dd281558e052312e50722b666236b6635ed66101de5de9489dedbd9df1bb948d3e8ea4de436dcca0177f5f97a03ef3ec2a13f45e966c43d0fc425529731a046e8b886dcfd0fd4fd99f4d668743b61b041988b5801dd5dd9dddbc9de1ba9cf9de44c4df0191577c5f677d6ed0074320054d99fdbb9abdab9388dc4fa89e5ac58c96e8fad6fddc0b668290e494e90f87720c954280441cca8180384c85c842dc2ccc8c3210ca010b584a973a054addf807707717727736e57744ddddde1ba1df6a5eddac16aa5b512327b7ee96812800ff66220c9007355333f413401ba19c19c58f0185b32166b01da9daddb1b9dafdccddb85c0eb90f5a842a550a015ea6e15aa1706a46a35af3e04b2987b61b045d0666d78bf9536dce81954b63b043b550a01edfb95a0402761be42a871a046fc07617627636be6b672a76556b403f4299da1789ae548c0261ccc15a42fa63867a4ae2265b85a63b7121525cec107d432676264166352a18a92d0ef83d152a5ce8101cf5cf9cfdae9d81ac9c99d856893fc891d91991d95ad57cd2adadd9e19dd1d968cdf149484b01c98a132dce8122606707512485db73a054883b6152010744aea85b73b05d9bb7eea28101cddce1ce4a9cd9dcf8988ed806b37396ff00edca2058803998f036e612014fc2a4a4cb73a048e007327337346af7356a76fb7363c1dc3b8ce5ce56cdaa97f58dd8e17ad8f59b59b03f42c8cbd9bcdb95e0ea52f99c95f588cee845772e90a85428042a1502016245ff72c0783f562213033262701cc1a91be1ccc26a72e963a66a1f506d32c62f13742201cb9cbdaadcc5a8dbddcc95b96a1cd58d56bd8d9a9979d8e5aa19a57a19a02b8cad9acb8a90ad86c15733a44720b6097fce89cfd7f14b8c88bbc4b4b8d7d4bc18dd09d2e8072d72e72f6f51a44839c2cdcd052ed27b5ee5eaa5cb74a04b840295098162a
  | 8 => 0x17a506299e99fd88ecabd7adcddb9dce1ee88f02b4b94791b90186a582bd50dd8ac16e84271a20d87548041e40210c841fed876905fb496576ee0a8431806136dca814216e74683fe5a753853d3fd839752a0569c7a97b62b050c5482c1839721a042a0c4201001873061d0183b061d9ba5fa9d4ad82c143f77c4617f1843962b044f660ed8ac10ae6b90a98318042d0c61482810a431080407e8061b9f80ebd289bb1bb5ef3d950ca4100186b060c8186d4b87bb1f9421860b050d5ee5a8cfa9afc02a10d014fa0a83218055d60e5d0a810018647b9061a0032a5cc157376f7bb3e077f6ac469061ddae83b610e010c7c9ed0325d0a0167c017a5ed418642797b86a96fa0b006367c3ec437652a04fa5ff6136d4a817a800183d060f8183f7ba06181ec81826061851d08a03857fc3f825cc86010618daf5ed1dc8210c86016b57386f100876350401d8c8815a75a66f27737756a26f37747b317c738876b62b0658ed8ac14ae67d6fb6b23e14ab125709a41a9cdca8109ca847e4a4fc3b83bc37515c95ca06edce4dc151d88681549721a05a8725f58ac10032dd5201009754204e36a849532a0725758ec100182e060bc18307ab060c5e8dfdc183246e987cb6b047e02c5b8dcd1ab9cd5e94887fb2d8e41fecb6290690ed8ac123b4ea6e37647666e47a40943218052819be62d94a81984b63b049319f0183b6fb1ef6fa42d00b752305ed5a93fb2d4a41753b62b05ba5a9c21d4c201a4c753a054ed88281c75d62b041f8077c774521b60b05ef19fe632d4a8167f01ff1ff5695ff9de5dc5f9418202214604ef6617335a60b632180488c0261d941060859eddc9bb088661ee5ac100b987305746f08732180403b6d8c153f00b986107b6e1da416f500ecb670402e188c12bfb18ca41543862b0471fa6ed66acadb85a05ae82f5bb802dcc9414623be46e548721a050b42a55060142e954c63b0407ea7eb7676ef17f0ad7f146901fa5fa95c9fadec9b9d6ad5cc7bd2f1c81fc08c07c08565532107d558d1a1591d3bd2646e40eca438050ea5ca8101f99f9dfa1d8dfa5ebdfa83b728e016ea6e35a74294b80a98508052e11ec78dfad2c02a550e011ea987b62b04acca42246243642952d8ac1008542106552d8ac10a54318058b7b3ee56816310ec5438050e1c868154c972a05ad407b97ba73672e7bd0fedc9804fe9c5f95792d8e5cc19c9cc90bd085d6d90a816706f16205337a14ed8ac185b620a0589c96e45933a44021ee1515f167a01cc5ca5ce19e98d55bd7029725ce816e1468974b62b04df0295086011600074213058d1aa98d807ae7af7b072b7b17237777b23f0497bdad58bdad9c98fc509599dca17dd9a1ba14554a9d0ed8ac12a23021d0c2014241e562000b7423057ebfb6d0a41
  | 9 => 0x116406284594a8d2848ce1ca586c17774a2a3c872a057bc0679061b41865062e418f44af7e262063363c72c771061a18f45816d1ea8187013f7ff853962b0470a85308042a14c601771537421a052e418707b277b6a76327af5ec0ec8538040063a818eb060fc18b3063b818f106189e8dfd418646a062f26a6b85bc6395ba537642a040060f418b1063b1aa91ec18607a1731061884f0186f72462b5f81320e567e7f75ac1370018b06a963c061b91e93ec4ed7dd984390032a1501061d58e800639418e60639d58c18eb063b158948c00639018e50639818610639c1839062b418e86a66c5a32b6e5681063a9fa818eb060edde58c57c5cb0183d7ff7fe77b72963829ec46c15c90fc25a83e65610608958018215ff3f07f722c3e75374210a9569515062dd4f01e95a8182d0018e20638c183f063941837062ac18e61666a465fcdfd10f818e97e97ea060e9584b81fed7818f5caddf1ff9ff5d813a018ae73f3a0063d818f330373c0a81724713680065325058a8187f36900183d060d418e43649754329044163843952b0418367f16eb1ddddc9dfe9fe025646fa12e6f92f7075465060c018284636fb24a01998183a060c818e107f009752304cd05801834063c1ba50a5dd5c95fdbb594864112f4606f03361fb2c70f46f8624061e4d8c0062e818bb062f01837062f4182f062f8b85013e427063881832723774060d1fd9fd1fd42fd8d8a89ea018697eb7ec4360b75b863534ab4f37857f72e0a00ca8438043b210e01952b60b055a94f41b81821c8db54a054f43b720e0100ca8320418240c9421804bb1c8c48c45fc4e7ca9db5b05bb90ea54a811250ea32c0018b2062cc18a10629418b87ee439752a040062b818af062c018b1062c92d1ee818b5062d96f8ec56f14b47dd4b0329d4e0152a0018ac062b418ae2b300ba980042947b8ed8cc57d00062a818ab0609c18ad7ff061cc18ae0e67757b00edca98043fb72a0112c66a06c062bc18202734bf5f65f56f176206089f91f89f8c1fc7b9bb8182852e0ad78b31bcc00c8408172c42370eedfd5e89cb836fe61be45d10e1486816f00018a50629818a70608818a87fa061b818a96f90a84308044a003261c41435210a041863062a5ea5c8dea9fe9eed3d93ddbadef9ef0889ce01ad4a1ba066ed6f40d45350ec98380582707230018a07fd0628dfd41869062916bca32b7a77a87f87b95607397bc061b15960e594a8142442500187e061fc18a07fb06285fcc186706288cb1a9da99cd018a5
  | 10 => 0x1634062983a519c192b5c69c1836062e5f9819690628caa8025cc841064bd90ba7625221f61058a132a4e8184a953a05ebc0065e4197b063d8197c063b81962065f40321cd011a20b6770065d4187f0668018a0063c018b1065cc1831062d01832062c9f841964064cc18aa062ad5cc18f85574fe0874318047b1d88e3b0009742104715f98032a5501064a4196a064c818ee064d03b5d0e01064c85dc18be74db52a040065d418e7064ec19767a7063a9d2a54a81060a8187c060adee82ec18f1a74b62b050b83f0816b2af00b952705ce588681921b60b05ee5cea48681ca9d62b040065b0196d062f01922065c9de4193e0cba73805cea50a81001967065a0196906390196a062f01930065adf841cc842011e70e00649c18c84201065b0186c065b4186d062f418324b47fe061c018a1062fdeb8187f2e5064c5ccc18e50619818a27ab739652a05ce590a81075728060d53a5be4ce1d0e58ac1753961b04ed0186d5a0063b0186a0ad0619c2b81fdc9dce42d4193c063f018741b60e07b34fd76e83a952a05dd432a5c601062b00064fdbfc183f36616800193d064f8193f062e81960062c8192606585bfc19c1e8784196406191ef819650619418b57f366b6aa6ab063e0183b7f6062dde99fdc18777f5062e14e1e8d6d2ea5d52416781740e7064e5c0786295bb0ba5b0178061898e9900cba32055c801d50c016bf0097532059cc182f6e0613a85b62b053c418f17f6357f57e0529ef470ea9838068ed90a817fbed6421904d0019361c52f698b642a0407a37b7a3c752a05e8c0064c818ad06295fd83062d1ec4bc9bac4001931062b018a40eb5f17b0063c06c4861502817f4062c8bc2632d0a816e800192c064b4192f06284193056c464563064f401d508c10628c2ace95f9018a50e70e6a8c753a059eb1d7592c1ed64329040064a418a4064a8187c063c0192b4ed31400c985104182d060b8187e1640e14237bf062818cdfed8d579a0e590a815ea6bb5b10018a10649c18b369f80182b1216ec7f57f8457a4292152d8ac12a7183b254e010168dffe14e5cac1174060bc7d802950d010018fe063fc18e7062b5b854e5d0a814402a14d01481923976b60b054c5d82c12680a800b742505edc2993a52cc02e07ed0629c50f57e90018f7063e1a801874063e8186c0638018fb663060d9ae45ed47fe778061bdeb599418b27f5760061c41831060c9ec5ebdcf55b910fc061f9ff589c25bc4037e81e411fb007ea5a50f32be062940063d418f667e061c8186a062f818f917949add9841834776061b418b07f37ab66266373e061bc182f060c1ebce5fc62d061d4183273b56c3c3e8187c67a1317fb7e60a8543804b7e91f21401d0c9411671e9261
  | 11 => 0x10659418f20629818f8064a41967064a018a70649c18361f936d5e8062cc196d559910d0183306694199637d1f20094325043e9d99ddd3bce7a2065c057e87b1062f847b2064c4197b064b87d819780a3160063f8196777a0a477b0a57eb066cc1a23065957a83b5d4e01067fdd76d0a810019eb0659819ec064f819b2067b4186a067c5e91e9c1977065d1e95385de5dede8c5066c00067a019e9067a81965067ac193d066c419ec061f9ee49b0e7e41819f006580fe6e5084241063b18e801d50d810648418a006480182f42d060b1d80196d3761eb3b96ab0dc89cb019f67e572f7eb3f27ec85a943a0419740019e406795999bfc19eb065cd8e03a078438cda000678c19e50658019e6064e019e70b8753805fc018ee266201863067a8193a3f31ec4e50639dbc0193c061f0182b6391350638dd9d2816b0dd421c193d73913663f0019e10678c19e4064d819aa067942e1d5201063c94f1e8829019e8064e0fc419324e36ee373063f0187a060a509dfbc880dc0192237563d0019bf06784193c067881934066a019e30db960805eb15f5b9498019e6064d82a590a016af6e5061dc196c1e70f507b76277f2275a76eb47b370a52b60b05ccd8e5f801932064a01937063b80066ec19bc064c019a4066fc523f07f1e2064cc18e6064d479dea42d908601fedb869041dc18ef0db8758047888e9b800066dc19b8066e41934066e8192c066eca23b07b066f818be066fc192f061b5b95c94cf81870064c418f2061c418f106080186f7fd5787371bd1bc52607a062e1998187b0711e10a73218059edf916e018330075323052e418330a9751805a8c18e3234066c4b9c18ba061f8183f00743210418626346bf0638018e1fec942905aa41962064d945cc8281859421a042a1442010019af064ac19b10648c1977066c9dbddc1dc9dcc18a00c8c818b5060bc18b606499a859b9dd9fe5ccdc8c36dd46010676220619818b8063a018677f66725aa064b4187c061dc19391018bc7f90af062c45064c81873064c467686b20019ac066b41929066bc1921065d419b05f476d76e061f88c018b3060b418b406490186467f63b0666210619418b70639c18667f56717625a9064b10064e018bb22c0678069c6062c818b55280a87518041879061d5d65886810ac7f6062bb25358ac1064b8186f064b402d0c9417636ad0019a9066a818fc065c019ab0e577f76d65da419af063fc19a4066e928818600638818617f0066892ac19bc22143a00dba64046b1a08754180418b83bd4402e988c1061a11c82a4c8601932b60b05054c8281087410805d2a4868174a621a0547ea00197d065fc18fa0668018f20659819a1066b8fc0e99eac18a9061760064a088418a40669418a5063d418b6
  | 12 => 0x52a01a76069dc19e777d7bdba97629041a7b733ba974290418b60669c1927066a418b30fe1f8060e0b84eb55f46e46ec18bd069886f8ed95e87c432950e010854308042150c6012aa068a90e5c86812fc6390ed543805536dca81001a66069a94bc1add907a81977001a65069981a67067881a68068b81a69065dc25508601067f55bd3069ac1a6c066f1fcc196f060f832a546010678c1831347d1cd46ac6067a9dc41a73069c16c9dfc8a1b969ced8ac12b685ca73a0419ef3a10c84218046a6a12d8ac17f9001a3f0698019bb069841a27069881823064c040699819b643f067b01969533067a419be0679c3f419e3060a818ae874962b041a320c74218041969532001a3d066e01a3e068fe172e9281067c17e419eb1dae01a62231062a819ed85ca43a0419beecaf64b0419e0067a019ea001a37068e41a3a068801a3b065f019e6068fc19af261065882066dc19290678d2a819e1735066f45b418a7067b40068d81a37068e019b3068e5bb4026150c15f42b9101936068f01a3d7e4067919065d1d8c182f5ee06989dc44e5fbc3985ad1d80068d01a35068d819b1068dc19a9068e01a082b8068ec1a3c066b03bcad46b819f5706b0196b0ca983804032a610177f7a0061ec196c063b019ac065b819337606a8061e019b262d065c45905b81a3f1bd065c1db909d60972108046ec7b69cad86c11a3379063ba0f29ca8157253c17b068acce859477e9a85b74b040068b41a2e068bc19aa068c019a2067d81a310612b1073636068d01a35066943a0ab869c19ee5419326376ac77b77a061d81967065a018e70669c192e0638dceda8c1873066b5fedcd08c9313f062adcf419fb422066a01a2916557063818a9cefdfd0433817917a660ea5ca81060c01927060c5efc9f94e9d0a817a40058032150a013549cde8182d001a28068a419a5068ac197d067c41a2c66e0054327057861da592c10669019e75e513e501a2d065f8196300fedb504019084c1edb64290418280ca530807fae5da414c03b2a5417690609018a6674427304bc183dcaeb98a0432ea0e0116a0ca8538056d8ca032150e010019fb067f41978065c019ff4740610097535041972063fd1b41863062d019743f86f816d066852e01871066d4192c164061b84ec0067e819fb065d819fc065b819e2067f5ee9eedef818eb27d7c18730b427a066e81920068841921065c5ca018fe00ba9730418b10648c1861064c81972064d1efc1978064d54c9f9819e4066901939061902d85e91ac0359094157d0668858c590883c742a060ea58a81060a9fd1fe60ea50a817f97a100a9532053a49b53a036e5520175cb94a0419ad066b00067c819f3066e419f40b2271066c54a819f8065a0193d066cc18fb7fd066d258ad86c1134065ec19ac1ed7e9539210a040067b419ee067bc196a067c01962066d819f12714c7d019f4061b819f5
  | 13 => 0x1069f01ab73370f9345066e8193406aec19bb068ac19b8066c4192d189e419e9061d01876061dc19a5061e56b8196c066f818fc065b419ee067bce80187a061ec4b81a336ae2b96b0069fd9884c1a981977874963b0419a14e4496813ac4b8a8418e7068f44c15f0efd5f4600b9325044c018b5165062d8a1616af06b94ab0ab59882068f44c44c84cc4d059c18fd001a2506ad0ab81a3a701a28166065a418f932e2b0001aaf06ac01ab1068b01ab2068901a7806acc19653330f5241ab606adc1a274e0066d019ad064a41d0c86012747fb7bc0659c18f7068a01968067a019e9063d019f2068b8acd3d4ad1aac1972066b86062c9fde12a58e814b437a061d018383ba3e74ef57785a962a04f9cad819ad092e87899e5ea94dc006aac1aac068801a7406abccbc5061b7236e568106ac41a22066a1fe019e51e9063c019783b5001aab06899c9c3b29d201066b4afceec19a90f3001aa706aa01aa9068901aaa067f01a7006aacc0740ccac3b5606ab81aaf067fc18e77f47b5066b1c99fd41960063c01a210658419e1067881a270688818ed061d43b8ab0183d065f0dd0186e238060c87bcb2f74e00a742180418377ff062a81839001aa606a9c1a2206aa019fa069b81aa9061981868065dca0720eb5019ac06ab419ad067f4dc818e500985410419a9064f419af063b419fe064f81833061ac186a0689018720eb67f068f8183a63e0628d9dd1f44068bc1a322d684fd402e50941066c018a7137062a018360b1062981a2d539621a04e063b84e0006a94183d0c8721804182b57e87a962a0418a3001aa17aa2ee066ad2dc2e8182e060c00067e81aa0062e52c8bc4182f061bdf068ade3bd001a7c069f41a7e067e41a7f067c41a6506a80e8418e12c1a43881aa3067d12d41a3506685bec19350669c18e5066d81936066e00150c8413fb067ed3881a671ad3e158032a1401064995f47065b018f82ea1fe062d8f411437621a04ebcae4ee818e500b97250419730cba538051b04b50dc8428153a921a044a40069d819f1069dc19e9068f41a783e3633065ec1a7c065f019ec067d019af068b81a2f068c018a84274284297bd061e1bc53c9d2a58a8122a060f93ec4c81838001a72069cc1a74067bc1a750679c1a3b069d9bc019a957d066a91bc185f2f60b8069e41a7a067a9e9dff4197d062ec19ac066b4192c067b019ae7a85753f2067c99b41a3e23b6ef062e088ce370377352ad4b1dc06ec4066c01a2c0698c1a2d749652a044c0025d08c12e0068b0183b0fa2e50638019fb068f44841a651bc068b41a30068901a2f067a41a2e2730fd066e83f80069bc1a70069c419ec069c819e4068e01a73065841a7f46c374
  | 14 => 0x1068e43c01b2906ca81a7a3a700a9765041a3b069ec1a3c068f4193b5be670009743005e88183106bd40214c98106bcc1970064e01aba069e82062b818f906cd818fa6bb438076001afe06bfc1b20069ec1b21069cc1ae706c893ec3b41b2506c981a767e3062a41a29068e01a78068e98851f81a3b063ac196406bd41af306bc8193706ae4a4a2c9da75a05ed537a751cc1caea76d0e8106b8818f8001afb06bf01afd06bf81a7006bfc5068c98983a419b106c881b23069cc1a2c06ad81a2d52c061a019b4065901a35066d41a36068dc19616f63210659819bf6e54a83b632506ba019fc06cc01ab8068e81a3e2a6068e41aaa068bcbe18e4b8420699dda81abc065b49f0ab4006be81afb069bc1afe7999c9f83069c89fcbd41963068d019b42a1fedb52905dfc196b2b826463568006be81afb069b41afc26a62306c801a7006bb58d41961068d02e5df81aec2632af06988006bdc1af806be41afa069b01afb068b988839439819ad06bf81aff069bd4a01825065801a71068c8193d43d069c81a7e06c9ca881b24666060ccaf1a843972b049e921c7c43b832550e010629018ef06cb026af4d2001af406bd41af7069a41abd06be179818b906bec1a6c060a8186206184193d068b819ae069b8182c064e81a746ef10dd41ab52262b00f8066c9ab6176dd2813bc0ed85380404a16ef7724ff001af006bc41af206bcc1a6506ae41af45aa0670be068a01af706be01a68068a56b3721d8e41066a01938066a41a6946f72d07632180419b2064d321758ec13f8069f018742ea3670da75380418e6feda76904187a0eda988060e550a810a606aa819af219540a050eea76d0a81a9b642a0418e2069a8006ab81ae9066ec1a3d3f0067c03a81a653e3001ae406b941ae6068e41aad06ba02942cc18a706bac1a3c22c060c8192d065f8298192a3ad14a8c006b941ae606ab108f236e5281067e41aea336067bdd901ab70c853180419310699c006b881ae30a12695eb42206ba0026108c16af064bc1dc1ab4001abe06afc1ae0068ec1a3306a9c1ae2066f01938062861da5cac17ff067c819f44ba0ac42436a06b901a35060ac182aba9760905e8419a90075427041924065d419216b8066a5aa019bb43f3e60c9521804fd13a032150601069d86881aa63a22a53a06a985db72a04006adc1ab806ae41a3406ae81a2c06a801abb33b44506af81abf068bc19ed066d4193127d2819ee5e20a6067881920067c81971067cd0ddad1ac93f818fd066dc7cc1a703f10df94197406aa01ae4067d58997d49f16ec1d97901a2d84ca73a0419a46a35a03e14e457f17f061c0006adc1a3206ae01a7e06ae418780669c1abd068b419e0068d41a6f067984c41a6057f13b069a1524c868113906a84af81ae9067e419f7001ab406ad41a3006ad81a28
  | 15 => 0x157f00edc8404ae58dc1afb062e8187b068981aa806a9c1aa9066d81ae70689d9c019b300cb83205c81d9c18a4064d20cad86c1062c0819d9d6cddf81b7506de41b7c067a19bc1b7b0dae818a706e81dad9d5af81b3806906abd3c01b240795ac06c85b8403729cc1066e81b790a04bc7600a138006da41b6a06dac1ae606db01abe06cc81b6d56613806dc01b7106b84182e063d01a7406a901aa50688d9b13a5d91d9419af5b177c06dcc1b7706de83254ca014ec06c6b907e219530a041f92e92dcb06dd9cf4006da01b69066a81d08420167006db5ad4ed5ad01b36019a418e3429066a04001b6306d901b6506d981ab806d9c19f9069069e99b84c4a06da81b6b06aed5d0196d062c01871067f01a7f069f81abd066b01a7d067f418b20764328041ae2069fc187a0629c18731d18119c1b3b57b067fc1aa606ccdac41aa02ed0c1a3a0669819ba008432605095ac59fdca1998006d801b6106d881abd06d8c1ab506d9018a22b806d9c1b6806ae0fc9ef02941a7b067e819a6062fdcf10a84852832369d2812676b507572f06db81d8025c84817344b1a9db32a04006cf81b3f06d801a6e069cc015084816f506bd01b6306b8818ba481b6b5696aa73b001b3a06cec1b3c06adc1b3d06abc1b3e2b25371290c19f006006d841b6206ac9ffc18e556b0629c1868067cc19f406ad01a75069d98f419a0735061c81a2006bc96881aa64ea062e41aef76d069b1294f8d8d9da01ae1061fc18be06da88061d9aa59912b01a7e067c72769d281067d01bc1cc1c0006ce81b3b06ab41b3c781b6006ac01866066841a7206ac82061d01b68061e9cf81a33065941aa6001b3706ce01b3906ad01b3a06ab01b2006cec18fc599841a6e66253412606ca01b3e06cfc1aaf067b418a406295ff01b64069c41a72069ccd901a74065f5a981a756e547b3c19a80db8528049560201b6d06dac1a79151841a24069a0306bac18e3429531a041d19e0f919cc006cd81b3706aa41b3806cf01aac069b81a6f069c1e918c01b280c94328041b257ba069f4006cc81b3306abc1aa706bec1b3606b804a81a2446b06ce41aaa067a018a0069b01a6e061ac19787a2062959c0f84210c820147127c74b653a041a7a069dc006be01b336eb06a9c2984f81a3a127069b01afa001b2e06cbc1b3006a8c1b326e60097435041a62069903f1b89b901aa5876974b0419e506a9801d90c81062e8187006d8b217592c11518c006ca41b2a069f81af206cb5ca5ea818eb06cc01aa1061dc1a6306990196f0679d8b91a4ee2136dce8146b0ed842804fc0006c981b27069ec1aef06ca818e83b006cb41a7e061cc18740698019e006984196c0698d6c032a14a01a85b63b04fb43b614a0144fa4eb99b96e8006c881b2306c901b25069dc1aeb06c981af3
  | 16 => 0x5bd81838329510a043a41be37e506beaa76d4e81001bb006ec41bb206cb41bb306c941b7906ed02941975141ba132806edc1ab706ee01b2806cb91890d41aea069a81aeb06bb419f676c6ff065e0bb86fdde90e8dfc1b7b543761b041bad45181be8006eb81baf06ec01b2b06ec41b2306ec81b7f1c1b0c985f01ae65ab241bb506ad41bb606c99add180182a1610622fa06cf018730638c1ae806ba819f706ca019f4069a8ce419765327ed17e202e85fc193d06f94206dbd0bcda81b711a03f9069b01b720650bd0bc0e41640e506dc1d06e8c006eb41bae06ebc1b2a06ec01b2206dd81bb132506b90288025d900106df41bb306ed01b2406ca90f8182843106b981a6606c981ae9067c819e6063fc197906e8c18e6060b8214c8201065a81ba0069a419fc065914a5d068106094182406bb0ca5042810607bc0bf7b70e006dbc2b819a5001ba806ea41baa06c941bab06bf41bac77206afc5d836f506de41baf06abc1bb006c8019706b113b06b881ae406c88206d8c1b2373b06998d90182906da419f90ab764064dc1bbf001ba906ea8cac19b006de05d5fd81baf37606b9419f92f833106dec1b6806780006e981ba706ea01b2306ea41afb06ea99068f02b01abd6b106eb41bae06bf96dcbc99c01b34063cc18b406b8819ef06c801ae006b853b019ec06c99806a9c1ae5063881bb306b90cc5be48dc3067a419ea7600688019f66e3854972b041b7a06d944ec1b6132906dc819f006d8819f76e1001ba406e941ba606c841af906ea0bf01abb6af5a106dd41ab9281bab06bf01ae7061a50d8197e067b41afe06ccc19ea00ba955041b60064c871603693e3081b3e138069e418f8001ba206e8c1ba406bfc1ba506bdc1ba657f06dcc1ba906ea81afa0619d0d04d41a3c06af819eb067a0c981828067b4206dd819f23392f006bb01829001ba106e8c1ba406e941b767e9062e4bc80250c8c106ea1db4cc01b3306cfc1ba5084310804c654828101aecdea13254e81520001b7b06df01b7d06be01b7e06bc01b7f2018bd06ac01ba206a881af306cd10b6a5ee5ac106ad419e3068d019e006be81baf065881b6722606ec402550841067a41b6e0ca941804406cd0cf90f47f9d841b2b419320a0439021504201001b7506dd81aea06cf81b7912a064e04b01b7c06bb44b418e3066f81a2f765066eced44bd0a04b8006dd01b7506dd81af106ddc1ae906de01b2a5b5061fc02a5d1016e62eb06aa81b7a06dec1aeb29095fbc1aae066f01a2d0a9066e59bc19e30aa36b06be6a76dd2813e6742b60b04f9dfcc7ecfa15998d0c650828107506dd4006dc41b7206dccde4cd01b77065f5af819ec06dfc006db81b6f06dc01aeb06dc41ae306dc819782e606a941aa656b13d06890c06dd41a7506dd81ae60628c18f9
  | 17 => 0x52edfac006fc41bf306db81bf406d981bba06fd41b2206eb0e36906ca4206fe41b6906ca81b7c066cc19b4066d81ae3066dc7e81b2b068e81b7106cb8cf4ac088819bc067e01b31001bf206db41bf306d941bb906fd0da01b2734606fe01b68066d819b2066cc19b506b8819fa081afb06ca81a3906aa81b2c17606dc1fac1bbc32206df0abc1baa06cd598c19bb06eac1b233fa06dec1bac27a6294652ad33c06df81bbd27b2a106eb41a6033506e901c2406da41bae3f327d06ce89f8006fc41b6c06fc81b6406ee01bf306c841ba81ac06c9d7b01a81bf706d9c18b40649019b306b841afa068e01aa906da419250c19bd065f81a3f067a46b41b7406dd41b7726306de01b793ec06de81b7c06df81b7d06e801ba2201ba1432b60b041b7e062ac19ea001b6a06ed81bf106f89b841ba3066c81b6506be9b881b7b06be1b8c1b7806db46c8ab21d2d8ac1066e0006fb41b6806fb81b6006ed01bef3635e81ba201bf306d8c18b0065d819ae066c01abd066c41af606c9c1b6506a941a34066e41ab17e626406e8c1b377be241ba006bf4329c8601065e01979067906a01c217e806ff819a106d981b6e0679888450629e9f6d0a8116a0c93218041b7306dec1b7606de41b77753942b043f07f41b6206d80006cec1bea87db42a041b3d7be068b92b9be4006f901be506f981b6106f9c1b3906fa01a7a33c06bed7846cdf181beb06fb01b3c5f5062a4196f064c418f206c801aff06cf81a7e068a9b9c18fc06aa9efd5d01b7c06cc01b7906bd9b801b3f06dac1bf473306480308bc8186606dccba019be065cd1c95a03a0196b0fa0fd0fb5370fe0ff067801b68001be506f998adfd8196706fadfc4006f881be306f901b3706f99bb002e9d8c1876943b042b91b41b387fd06899bc11a41a7906bec1a7a064941a7706c914c81a7b0a80fa0f60f7001bbf06f801be106cf01be206cd01be3181f41af66ea681be606b981be706cdd1c5191aa41b6d06be41afb06be81b39069e41a2506bf5cb818fb0669c749bf402610cc12644a306bd1ae99fdb8c1b7306dd1ef84068bc1bba2421508201467429310a05c9c006ef41bbe3aa6f06fe06f8c1ba80a706fc0006cbc1bbe06fa818fc06cc81af40688c1ab57e006ca019e7001bb906ee81bbb06cd81bbc06cb81ba206ef4197e063901baa301af05b6501be006f841b310776e246b06ec8187e06bcc1b3306bd01b67067fc20a66b506bac29dee9ba41a2a46467906fc0196846777153d06a9c006ee01bb906ee81b3506eec1b2d06ef01b6d06db81ba906bb99fc2a1dbc1bbf06afc1be006cc11a8183443d0085426041af106bcc1a7106bc819fd068a01af5065fc86e60095420041bed6e406ecaa56d86c106fa8e90369d52010a0060e1d46d82c10e9
  | 18 => 0x41c2c06df81bf2070b5b8c19ea067b01afb2c1b3006cc41ba106d8818e906b881b6306b8c1ba306d901a720609818ee06091ef41ba906be0196e06f8df81ef9c981c3a11f8c19b609b9c1a3606ac41b7706cbdad819ef068a1ae01b7f06a89bdc1ba46bd068e9ae40070a01b7d06fc41c2c7fd6e27f006e801b6106b841b6206d8c1b65060941a29070e81a7906bb217250a817ea001c2706e8c1c2906dec1bef070a9ef41b247bc2019e7067a41af806cb41b2e06df8187b06afc1b3106b801ba006d85fa01823060841822067d1ee98d9fe59b8196b141bb106ed1c8dfe01b2c067e019ec068955ddd069fffb6a5a41662663070e41c3706ba41c346f37fb6f2a7db32a043b69d601001b7f070941b7706fac1c266ad6bc1a31018f506ca41b2a06dea5d4842417f662f06ae81b2c06aec1b3c069a9ff9ff1ff4182066906b941c307f77f97fa7f8060941b2b06c9819e86ef066b216a4ca81734066c80070841b7c070881b7406fa01c231ee1c270c0709c1b77066a819e10678819e406bc41b2a06ce41b3b06ae41b7906ce81a68066b41b3c7fc7fa066b8b06cfc1aee7f2070d9995fed99ded9ff5efc1c336b77f4070c41bfe6fb070b81bb57f506eb41baa66d1a066e7f74e87f8001bff070801b7b070841b7306f9c1c2237672919b2c1c2606dd819e40678019e10678c1af006adc1b2906ce01b7806ce41a67520066b1fedec819ad06df8196306ee1ee046fa0610097431061e50ca817f14ab06fd41b6a070c1a9d6dc18fd067c01baa06f81ad4006ff01b7806f901bb0066a019e006bb436e58e016ee06ba41b376ef7b106cedbc01bb06f106ea05a41ba56f2001bf906fec1b7606ff01b6e06f881bfd06ca81b2b06cb1b84337106cc56241c2106dc5ad419bc06bac1ba4066fc186e069cc1a6206cd41b336b66e3081bbd6b4068f41b2906f84006fe81bfb06ff019ec06d99b9c1c20068941be533d06ed4006fdc1bf906dd01bfa06db01be006fec806ca01b2906ca8dbc1b2f501bff06dbc1b306b306fc019bd066e419bc06ba41b32069801b3306ac5fd2a5ad82c1081be206d898f18f9fc81bee62f7b6070918c1ab81c27070941bf506fa5fb19981c2b661070b41c2a7f4001bf706ef81bf93fb06cb01ae706bcceec1b6d16106c801b273bf06b90006fd81b7106fdc1b6906ef41bf8142441bfc06db11d41ae61fd06bfc1b2e068f48941b7436006e801b7f667001bf506dc01bf606da01bbc06fdc19fd40dac78840c1afa06fec1b6b066d419b806b9419b9065f819a106bf81b2d06db419a206cc019e00678419ed06fa81b3306cd019ee06fa01c24066b01ba006ee01bb9067bc1ab2067c01b67066c01a64066c819b106e841b7e6eb6610668e1f6d0e81
  | 19 => 0x106ad41ba906ca41baa62352a4690a54208054adfc14a99914a1dcdee4187f428310a04192c983b61b040071ac1c6c06fa01be0071bcfa4d06b94184606d071c81be3065fc182d1c19b906e941be506e980326158167a060b41af606ac019f6071994e93e036710679948d9c819b2762529065cc1b287ddbdc6db941b6fa5c874a05ffd49148d4994940067c41be5071ac1c31064ec1a2f0c97658041b6e06dbc1b6c066d0186406d9dff41b71060c819f46fc06c90196106be01b2f001c660719c1be306eec1c2f071a81a7006cf8032a1cc17ff3e3071b01bbd72b066c81b7f06e801b33061883064e01a2c06d941b300c85408041b3b001c63071901be006ee01c6706a919a818f406a95aedad81b743e100a987104f981bba06aa019b50da9758041ab906dec1b7c06aa819a9669065a952a1ce8106d85d95306cfd006caca066d40070fc1c6006ef01c6206ed01c280718c1b657316b206ae5506106fb5cb41c6606edc18be341975066b419ac201b7906de8197806a94183c765065ac5f819b27f26ba4ee578066d1008906a8dfe4a72572b5e6523061bd4881b3f764064c8f6664819a7001c3e070fc1bbb071841bb30709c1c6206d9019e9730060501c6506ed818bd301974066b019ab06de01af806de41aa7065dc1aa406dec1c3a236070f19cc19f06ad5a16ac5a206cfdd8dfb1485052b6696654f7066983b6a12014aa36dce8142a971a04197b971b60b04ca1c4281001c38070e41c3a06ed41c3b06eb41c3c6ee06cf819e372a69aac1ab2381c3f071801bb0062dc6065b819a606a941b7206dcc1971069f9bb5c9019ab115c41ae906aa81af5731066b41afa1c3294ca014e6081c3306bd48bdac99b08067a5a995e9a955edcf0b240070d81c3706ecc1c3906eac1bff070e81a60069e9fc1806cf019e1070f41bae31b9d794406d841b7006dc41a7f06691b901bb6069f04cda955c1a914d1cec1929198f49065f80070d41c3606ec81c3806ea81bfe070e5dc41aa606bf5706abcb06cec19e0581c3c06eb40254c841064e019a20668418b300dca930419e556d06db41bad06db81a7c069e5d9da8819e306ecc1ba16a1070b00321d10106cb41b337374e106b9e976dce814e16ac5750ca432806936dce810dfa54b559419220eda548058d41976001c2d070b81ba206fd81c3106e941b3806d9c1b6a5217bb0eda428053e41974633001c2c070b41ba8070b81ba006fd01c2f067b019f006bf43070cc1ba3063f98b01bb932606b901b3606d941ba506d981a7472006ed8186d06da0182806ead9f81bb46b606be81be519d658c6817ff068adf91ae5c981a7b06bc81b6b7ed722179721720066dc1a2a0649019bc06cbc19ba0669019b5001c29070a81ba6
  | 20 => 0x418f10689c1bf406fd41c3406dd01aa2061cc18b75e056e060a4186e06eb95c0197f06de018bc06df0206ddc18bb06da81b2b06da01b6c06dac1ab677d77e00187c07200186f06e996a01ba9001cb7072e01cb9070d01cba070b01cbb77d2b3281b31102b41cbe06ef81b38072fc1c2f00fecb1041ba106ef01b6c068901bf006fc41afffcb8769041a6106bec1ba3072c41a7d06eb41af906be01ba606cb41b2506cb8b06dc5afc1afa5795a606ea41bac065e818b7001cb4072d41c31072dc1c29072e02a81b2e0b61c1cbb06eec1c2c6b27a2068881a21064cc1b6d06fb81bef06bf41c2e06db818f4069801afa070d01868069f019f906acc1b2d28187766b196e4186b072b41ba206dc41a295695bf06dd8277e072c17841bac06be01b2c57876563b7a0001cb5072d81c7c072c5e983dc1cbb57666706c91eb98e96e436e94a0152a931a0509cc4281768017f56b5ed41869764068f01b6d0a906dc41b2006db01b60001cae072bc1c2b072c41c23071dc1cb20a406ca02c01cb5070981b64067ec1b6706fa41c285be062adab9cf57d949d8c6810619c1afe06dd56fc18aca5b632a04197f065e01a2806ec41ca5064ac1b6906db80072ac1cac072b41c28072b81c20072bdab01c390610a106c941cb206ec81c237a0638dc8764907721d864100dc8710419f606d841be206bc459d0bc1aee067b41a70066a41ca10075437045067e81b7f06bac18615e006bfc1b7d081b725757ac5e506bb15ac1901b7b06df8196c062a40072981ca706fec1c6f072a82a01b2076c06cf01cad06ff81d1adc1925067cc1be006f841aec06f8c2067edeac1be607056a569076568079065e419ee6ad001ca5072a019ae00873240419ff5e206fc96f81b7f1a1729732001ca3072901c20072981bf8071b01ca7061f003b6e14106bf01e11a4291a8c1c30072a41ba906fea1f6e5a812ea00dcb830418bd775067b8196606ee81b3a06eec1bbd066e403590d4106d981ae5061f01b3c071ec19670699c9dc7062d0197256c064b81b7f060b41964179154a021ad060c85f54d4187f0699818fe5a55bb001bfb52906cf1cd50f81b60063fdfa418a0062c9fa01ba4062dea17192c100a85240407a00074322041b2f1735ba529001c79071e81c7b06fd81bee071f41aba6a03efb987639041af2062d41e81c7f06fc01abeedb6439041bb106cc41bb2060c01b6c53006cd0183d065ac36a6160152e066f83067801b7b071d018f506ce01b34a8db74a05bc0182206646f7f766b57b53f53877a6a06819c1a94d1b067c1c066d5d001c74071d41c7606fc41c7706fa41c3d071e0196006bb81ab547d06dec1b7c06fb0506ae81b2c06eb81baf060a81a3ca5cb84a041b7d569842b61b05c9c1b307f406ced1b01b3a528431a040071c01c71071c81be5071d002150cc106ac19d81be7
  | 21 => 0x41cf8071a4197006cdc32948601101baa06ce41c2b3b306fb818245b30ca54180438948e976dca81062f80073b41cee073bc1c6a071881cf106fcc1a78b987609051883b81cf307190196b069ac1ba60709c18fc063a1ceda91a95ab9bfdac1c801cfb063880073ac1cec073b41c68073b81c60072d01cef0ed06e842073c81bf2073cc1bf30718dbf01a3806e901ba5071941c2673206f8018e806ea019ab06fac18ea066c01be9062841baf073e9bec1a6a0639c18e1063ad9d4183a6a3063b41a33720062d81a7d068d41bf06ff06ac9bf81a766a473a001cea073ac1c67073b41c3f072cc1cee23d0738dfd01cf106fc41c62067d81a3706e8c1ba4071901c2506398187e0699818e7068bc19bd063ac18e9727073e430638018ee6760638418ef0638c1c780638819eb26b001ce9073a81ceb071981cec070f81cb2073b419bd14b943ac2fc1cf006fc01b6a073c41bf107185406dfc1a37068d819f7066bc1ba206e8c1c63070915068841b2f06adc1c64071c0187d06ef818e6065e01ab1068b81be9066b819b106f9c46f90639418b66f706de1f981b58e81bef0e5065a01ae80e76fe06d8819ad06e99c99bfc85d0c28106984325c86010fe5fe0e4073d818bd001ce8073a41cea073e81a296a1073b9c901a22061e58e9fc00073941ce60739c1c62073a01c3a072b81ce90839c2ec1cec06fb01ced070f5ed88ac1a33066ac1b7e06ffc1c20070fc1b7f066e55c81b2b061e41c6c56e66e630068a818b1068a01bb3066b419a8060d018f9061f01cbe06fac1bba570069063e9df01a81830063f8182f001ce4073941ce6071841ce7070e41ce824622e5c2e8e441ceb06fac1c3c5a506cf4187e5b000edca4041be806fa41a3106df01bfd06ff81c3d06df5ae861fa063e81b29061dc498717206aac1a2806e84c570075061f15b01a64063cc19a600da973041ba7072edfe41ba956d06eadde41baa060b56e81b34066d819e636dd681063e81829829431a040072fc1ce0073841c3c073881c34072a01ce32bb229482d49304073981be606d801c3729506dd418795ab06f901be55a01e0068b419a506de01bf906fe81c3906de4b06dec03fb29014a5063ec1b240fea988041a2206a9419a518185b9d8ac18a34fb06dc81b71568066c4189dd15c418f6060a018f20609c0072f41cbe070e41cbf070c41ca507380624f0b206f8c1ce4070d0187606f897941b7506fd81bf7070d9798182b061c01aa406884508186f06cb81b7a06cb41b7e06de41cb5068e0197f066bc187e1018bd001cbc070e01cbe070c01ca4072fd7901875081be2070cd79419ae06fd81c3506a8db8c1a37561072d1ec02fc1ba2063001cba072ec1cbc070dc1cbd070bc1cbe061d0a9978c1be0073841be1073881c325e4
  | 22 => 0x1066e01bf206e881bf352206dd41bfb43f2e167a6e906e95cb81cf23ef57966f2e32e22e53ed001d38074e41d3a072b41d21074f01d04b8a15113a074fc1cb04fe2ab071b81c3663d06df419b706a981bf106e841c7306fc81bf5771070982a5d060106df54f50f49f4c06fec192406bf818256713b50d79daf81c383b6070e905cc82811e1001cb2074e1f8cff9989d8dffd9800074d01d35074d81cb1074dc1ca9073f41d3807206ffc1c3a4ad07012a18d074ec1c3b070f01cac065ad3e81c31070c81b7906a881aa106fb41bee071bc1b7d67707089dec1b7a064c59e83e0906bf01bfea8db75a0588019f3621070d419f8541760b053f41c350a84108041b7d5644fe06486125c8681001d2f074c01d31072b01d32072901d3306b125201d36070d81ca763406dd018e6069f41be9071a81d2806ff5dd81b75064ac196b06fb0406ab81af76b80c18fc070d41c2007806ef99dc192f074f819256b985db32a0419255f5001d2d074b81ca2073d81d3106f8c4bc88868818a8074d01ca573e0fb072ac19ac06f9c1c6877406dcc1a7006fbc1928064a4196906ab01aa2063e9af5dd4193d781ce6661675074f019236b7141a75120001d2c074b41d2e072a41d2f072841d3006db5ccc1852884b9af81c33074d01ca406dc9afc1be60719c1ca606dd41c6606bd1ad57801b76985b61b041bff063e018e373906ee802148401067bdaf98d41bfb6ec73a7f4070c1bb81a72637069fc3f59b5b4f0064981d39a5db32a0418ff001d28074a41d2a072941d2b071f41cf1074b01903f8181127212a074bc1c2f074c01ca006ef9e7d6e89b7b2a5da41066981be1071881b7006efc19fa0b206db43fb2960106fc4187556506506bb819f2060f43b661601213ac1c224ea0708d3fe932e0e815f2537543760b05adc2a610601063ac18f253641060c82810043100052ca0c6d82c14b2001cfe073fc1d20071ec1d21071cc1d22141b3f4d49c1b64070941c766e0069f41ae606ee01c3976872676763c099a57d1ab95bc0073f81cff671218430a05495091fd53d8021d0881061f40071bc1cfe071c81bb4070d418f66be98db32a041d28063bc0073e01cf906a841cfa071d41cfb071b41ce1073f01a640ee41406ffc1c7006999fa4e3c1bb106ec81b61070cc1b3e73f06395bf819eb0a306ed54ddc81bfc1bba06981aa08081bf96b03bb5ff6366b1063d01bfd5696ba0638daf01bbc0749c18fa063b819bd6a46bb001aa0071d01cfa073801ab90a97318041926069881bfd3fc069d41abe06fcc010c850106fcc1be35b80e8101be05e3061814a0010c40810639029504201527001a67060943063985063880073c41cf2073cc1c6e071981cf506fdc1a7c06cc919c3cd0b01a3b
  | 23 => 0x41da7076a01d23076a41cfb075bc1daa06dac1ab106f88bc06a01dad076b81cfe06bd01b235fb2eb0a006fbc1c6006fb018ba0e906b8019e572f0ea4ae236065cc1c6b065d81c35141cb50085321041cf8081a3c4b906fbd2b01ab4533532001da5076981d6d181aaf068985067f01a7706fe14d81bf3537318420a040076881da3073fc1da5073dc1d6b076997f41da9072a41cfa5fe070ec1cad06fad881c897fc1be806a9c1abc071857e17e40076841da20768c1cfe076901cf6075a81da506a076a01ca8073e52bc1cac070ec1bea721074857d5fa01be7074f5cc41b696775e45f24a36e267f5e30a53108041a73068dde9d6fd8f54e1c8681338065bcce40075f81d7f073cc1d67076886801b6306aa41af906d941da5073d819fd06bb01afb0a8742805e902c81c3706f9935b706f8d7c5cb41ae5065b457f8183001d7c075f41cf9075fc1cf1075941da0072881b27061b8b985f81941da3073d01ab2441d85a81ca7070d81be57ad06ad01cfc6e206f89481c941af1066ec19690ad33174a06d841bb8070f9ec57c1cb01b2e7f7320062c0329086016bf4e352152c073b99a032a0c6017a1101ae2416d0196a0eda43806936dca8102e5c84241972b60b056ecc61c8281060ac0073c01d76073a01d3c075dc1c7906bf81b05d43073ac1b3906cd81c65070b01c7e06ef01ced070b41cf306d84196e432073fc1b2a065981b3e074881b2906da41b7206dac206c94be818a707484bd01cfe001d73073bc1d750739c1d3b075d81c6406ec9deceb81c79071e81cea3a7071f41bbb072b01c2c073c81c7f072bc196d073f8e88186f075a57cc1867074801d2a061a01cfd33706cf8cd80075c41d72073b81ce6075d41a7d2bb173071dc1afc181a81d78073a41ac1abe070a81bba073ac1c2b5e1071f81b3f073e050964218052941b2606dbe1ea50e812f276857976406d881c70317420a041e40075b41d6e073a81d70073881d710708cadc5bc1c7306be03fb2a201281d7307391df41984e82a5c8601073941c2506ec401cc8481064ea5d2d82c1070be5ced0ac107b101afa06be0861d028177a065fea36dca81073a81ab006ab01aae001aee072e81d2e075a41b2806ac41ab9072f41ab2073d01cbf53a972a041b321dad45800075901ce0072e01d6700b9723045901bf8069b81c68072e9eac4c0df01bfb072f01bfc7ac065bc1c2877506be01ce606d841b3e06aa2a36d0a81201aa906aac737d181cf0141b67100075801d61072d41d290759199458802150d012f6075981cb773d12d1c1cee06fe01c6a06ea01cb906fe5afc1cbf06ab8193a06e941ceb477070c41af55af06cf81a23778073dc1c250738c1b6506cec1aa506a9c3b694e01071a5d942a04192ded9f64b041d83b65d60197db42a040074e41d3a074f01cae074881d3d06bf84ec1d60072c41bef
  | 24 => 0x51e40076fc1de0074f01de2074d01da80778c8065c87842a01de6073981ce7074dc1c78073a81c28071e41d39074fc1cb56334262a5075e01b75077cc19ad066bc2073903c01a3e06ce41bbe06fedee01b4183206fb41d6906bbc1d6606e841d6a06e941d6d533062f01d3a33d06ec91dd1cc66fe474472475070ac0076fc1de0074ec1d330778829c20689c1971074d81b7f0709c1d38072d18c81b3a075ddfdd8cc1cb362e069d5ef41bfa6290728c1ced740076fc1d3a077801d32076981de106bb01ab00a6065c01ce4077941ce5074d41a7d06a8c1c76073a01c26071dc1d3706a881d3d072cd8c5090a8c1977075d98b81b73077c41bb50739c1aa556d0738c1cea161071b419f41419e30c8ad0bcb859721a041cea567073ac1aec353b80076f41dbe076fd0a10c41de356606dac1af75687f4068f49ad3bd380c5508281568001d36074b81da2076f41cab066841cbf074c41ce2070881c7342f072f489c742b001db9074d41dbb074b41da1076f02742841cbf073801d3006de41b7c072a81a2d071c41ce3070841b7f42c067dd3e8197a074e01cbd42f075901c240739d04ba074f41cbc430001db7076e01d34074b01da0076ec1c6d29c081d2f7e8062072f01c2006ff418ea06df819ab5f6001db6076dc1db8074cc1db9074ac1d7f076e81aa2071b1b07f060b89072f41dbe074b9f9c025d498133e06b8c1c6e06ff81c6f074bdff1bec1bfb069801d7211bf958019e2066894e41b7d06ca819f442906dad7cc1ca60f34e2071906cd5181b7f06fc418bb62507388c073901aa6341ce37ee06cc41a7806aa019776240c1cb64274204251e8075969f6d0e8106ec00074a01d7c076dc197b424074ac1bfb42b331071b01bfc06ffc02e58841859621a040076c01db1076c81d2d074941d79076d01a674e4071981e41976074a1f841bf9071a9bd81bfa53406ddd2f57b81cb5401bec6204e5071d81d3406eb01af685db42a0419a62be001dae076bc1db0074ac1db10748c1db2071901dc74c1db5072d41db607499efc025d09c133eb974329041af906fd41c6607499fcc1bf206bec1b26074b01ae806dd019eb735072c41881c7d065e4197c0074212041c3a2f40c1cba0938c1a622ba074bc1bf506bc419a2001dab075cd2f01a60069f41b26001d26076b01cfe076b41a75072c01d210718c1d23071bc1a7a42262b06ab81d2d071a01ba5001d251aa07108d072b45d8b001da7076a01da9074901daa073f01d70076ac1a7306db01ab20702eb314ac1dae072b81cff070f41af5066f81c61074841abf06fb41b6f730071e01974065b52d01c365e51c27e0068a01c6d068f90801a3d072d81a7806ab18a41c66074ac1ba3001da6
  | 25 => 0x41dff078801e21075f01e22075d01de80788c1d25063c45588843a01e26075dc1b35078c01828070b41a7e072e01d2a075e41cb9074e418300053213041ab506cb81bec074ec1c64062a01da5077d41a3d061cc1be006f841be406fbc1ab6075b01d3e06fcd5c81d6406fd41d79325410a041bfc070b8e72a941a040077ec1dfc075e01dfe075c01de4077fcd947f43901d2106e982c12078881d22075cc3d43074981d75074d81d35071901b6c5f8067881d38181de1064801df2201bf70ad06ff81cba061a42101c7806ee81b3e071b01c6d001d77075bc1de3077f81be0076941d72077dc1d70076a01d341e406f9c806ee00077e41d76077f01d6e077881dfd3631fb073fc1ba4063ac2b81c23075c41b2f074901d73074cc182a06f9c1ba5074d81c3f06db01df07a206db81bea1e306e987081bbb073ac1d39076981bfa101c6a181bf90ab06fac18670769c1da4001df8077e41dfa075b41de1077f01cae3621fa0ad081dff075c018290f206d941d72074c81b6706f98bb81aea070d01aeb06cd81b7406ae81b3706adc0077dc1df8075d01dfa075b01dfbe643219041dbc072b0d807e01cfc06e842ac1dfd075bb6db992c1ca9e64b041bf0060947883b81b61074b81ba0074c41be1070b81deb070c10c01b3a06cc81ba606cf01ba406cf81b3306cec1b34001df3077d01d68076f01df7074e01bb21f51e1269077e81d6b5ba071901a72072b01cfe075b41cad074b459ddcc1b7f074c018a206d881c2d077a81bf40638549d90681070b81be3073901be9141b3006fc45894aa50681941b60b04c9d04281067fddd9bd418a772e001d63076dc1df200dba97041d6513c0759c1d2706af81bba076cc1be906cce976d0e8106cd03b694a01001dea077ac1dec0759c1ded074fc1db3077b831ec0b35f1077c41cf1075881b6e073d41d64072901d245f676a06ee0206dd9ea01831070c1ea41b6906ec81a2906aa41d7706ab01cbc06af41b6a06af019fa069c81a69073c00077b41b3a06dc01dfa06dbc0077a01de9077a81d65077ac1d3d076c41dec44a18cc82c41def073bc1df0073c01d60065ec8067fd3d81cf3075881ca2070c41b6206dbc1cae075a1ad04981ced12b2ff06012c073ddf5e5073d01cf1075bc1af8072b449c1b241018ff1568d2ed691ea81af70ed9838052d6636d0a81075a81be2001de8074e81de90ae067f12f01d3d4bd071f81d3f4be06cd40077981dad069ec197d072e53a41af357f5a0001de3077901d60074e01dac0779c1ce91e50ac305077a81d3b065d9d5084241b742109041a60073b01c2a071ec1bea0728c19bc075e425be075c01cf06610a3641df50f206f001de0077841d3d0778c1d35076a41de4060cc1bee1e20779c1ce7073a01d38073e57a81a3f071e41d3a06eb81af00759c1ba206e991f94d01b76074ec1bbf478
  | 26 => 0x41be500b874705a981d6f654c01cbe535081c2006cf41b2a52457c06cbc1c2c06cb81df106eb81cee073d55f40079a81e6b070a92077c01b79072b95c80079a01e69079a81de5079ac1dbd078c41e6c33d070b41b732bd3b213107f0612c1e6f079c01de00779802dd50c1067e81d20074841da1076881de1072c3fb6d524106bf81d3c6ba077981a2006f801ba107288021d0d010748dcc5a8419b4246a14ac197c1a9074a860bc66206bf02841ae6072d81cb7141a7e097981d3a06bf81cea53453053d06fec0079981b23078941dac0a8320806636d4e81066066a81abc069e00079901db607995a0c1db9069e14e41cfa076ec1a7906fdc0079881dbd0798c1db5079901e710689c4a41dd90759c1db86e1073e41cfa075e81d7b076e81965070b419a306ec5d9c1a71539078981d6506bfd4e01c3c073fc506d9419a806d903841d28066ac1cb2066aaa31d4a81069e00078f81e3f079801dbb079841db30789c1e6206da461275c1cf4079941d65076d81c68061bc1cf6073e01d78076e01bea072901c2b071e01c26069f41b7806ee01ab606b981bb1073f01d63072c81ae00d97428041b30065d01aef1390c1afc98db43a041afe070e01e22001b7a2f106ad6972e0e8106bb81aef001e39078e81e3b076d81e3c076b81e22078f41c9ae81dfa072f81cb3481cef32e06d90ab81d60076c4186a076dc1db3075cc1ca277f071fc1db95bd0708506bf074a99d41d24074f8192e067fd5999dc306dcc1ab1072b4206da01b2c5f5737073dc19f3001e39078e81d2d06ed01ca706bbc1aee071f01cf6001e37078e01e39076d01e3a076b01e20078ec2dd3f44801ced078f81d3e076bc2b1fd0186866406e901ca0075c59981c7d075d1aae8cad86c166706ff8d91cb1af42950c201069dcf801a75564074c15941cbc1ae00dc971056ec196b36353406c9c4c2636dd2810729e10ed8ac1438210a0660ad86c153c982a0693260a810edc538041d25c5db84a041df7a3c542a040078a81e2b075fc1df3078b88b01bf106e941da21f8071ac1831076901c73071c01b7206e919a41b7f67e53a872a04ef840ec001e28078a41da5078ac1d7d077c41e2c074b81bb3063e88a83c4a7c1e2f076801b3e06a9c7d9aa41de94e3072b4806dd81b75073841da2071c41d625f1074a41daf06ddc1c6e076a019625ac56206ce01c743bd560625432ca3d62b041c260c1bb942b064ed4e41f81d7506be99dc1d22060b81c630e406dbd9ec3aa976dd2810033fa43207480207184183a3b03bb001b3067406ec4b800076801e2642600ca8300419bb56e42772d001d7e078901d76077a81e2506f941be6073cc7dd86a2077895ec1d28074a41d79563062e01d2c074ec1c6a074f81da1743961b041dba076b01b3a066e81873061072f81dab06eb55b10c10ac18f5063d80
  | 27 => 0x418a3067950a14c681774061bc007aa41dfb07aaa931d4a81072c41eb9061c01dfd07485c941d3e0778018a5061b8007a981e6d07aa019fd073fc1dfc077d4290c8201076b81a30079bc1a327700618c5e41b6206498ca1442812f0001ea107a881c2a077f81df607a941da707a20a8c1ea8077e41b20078f01db4073fc9bc1bee06fbc1d3a074ec1dbc076f41dbb073a818fa079b41c2d063a01ce7073f81a2106a9c1cb907ac81e29064901cae079e81de91c1cb706f841921077bc50758c1d7c064981ce5068a41d3f072d018fc072d89c818fd0c1e77067fc2a594e0106ac09f019a5275272001df40649c1de9a4db53a041be6273001ea0077c81ea1064ac1df5076e01db9076dc1cfa064901eae079cc1de50779c1925a8db53a041be4260001bfa07aa41aab067e40077dc1e7d077bc1e63079f81c3d070f81c3f076801cc9f01df2073941c60076ac1dac076b419a7074cc1da5074d01db5076d81db4073b01e25069d41e660729c5065901e737a7079c82062b01ea8069e01caf07aac19eb065f819ec062c818b352a001df6079f01dee079881e7d0779ddec9ec7076801da1077c41dab076b19a01d32076901d33076d01db5076cc1a76079941db6064981ca9064a01cac0659c1cae081964520065941c74064a81eaa072f4197d066f01caa064ac1929001e7b079841e62064fc1e71069cc1cbc079076e4be81dba076f018ee072a54c6582c10649c1929001e76079dc1e78077cc1e79077ac1e3f079e81ca0278101d20064841ced079f41d7d075f81dee4b7078c41daf073a81d30076c81db00629c1baf06fe41caf076cc1cbc072c01b29068901ce106ec01ba5074d01ba7081d7c06bd41cae070e01c39070f01db6076e01c7d001e77077c81e78078f81aac06fe019f7072b81d7c079f41d7d077981b28075f819bb62f06aa81cad06ab93076ce0a5d468107298b880079d41df0079d81de8078f01e771c4f02a81b0c079ec1deb07a91bd01c7b070f01d7e074b41dad076b81ded069b81bed06ebc1d78181b77074ec207394193106ed81cfb073c00079c81e73077bc1e750779c1e3b079d81e79075e41dea075f41dac077b1fc81c60070fc1daf06ff81cb8070e9fec1afa071cc4d01d6406ec0306d941b64078e01c6e06ee2176d0e810c0079c41e72075941bec06d901b6b001de4078e01e7306d881a660779cdb41d7a076a418f9076b00077ac1e710778c1e7206ce81d75077981da8077a01c3b06cfc1b73078d01d2d071a80079b41e6e079bc1e70077881e36079c419860c1e74079d41de5075e01da70779dfb41ba906fe4206f800077a41e6f078d41e70075e01b7c075cc1d74075d41df3001e6b079b01e6d077a01e6e077801e34079bc29149c1cf0073941904672079c81d72079cc1d730778c1d3806fe41d24075d81da5077941cb46777eb06e9c1deb4b3072c41e2752a4b4070cc1ba5
  | 28 => 0x43e818a6067dc03725cc1001ebe07b801e3b07b841e3307a9c1ee214b801b0f077941ee6078d93fc1def663073f81a3a73e077a41dfa0749c1d78075d99941d23078f81eaa074b41bf66e15f00699c1b6d06aac60788c1e7c06e8c19fb6e8078a018ee077f1a841a2067d074d41a6f076ec19a8062bc1e69076a41dbf975b60b041965070e1db4861d428107090a8018efa8db52a04007ae81c6307af01e37078bc1ea307af8b2bc068078c9ce93ec1e75077b01cfa077b41a36075cc1de5077d81d23075d018eb073fc1e3a06fc81ab56bd074817b01aa706ae002d4c941077f81ce50db95280418a46e211cc81da32a606bb01c3306fa1ff03076e45768073d01d7a67e67a061a01a3e079d84f81ced078881960a4db52a0589c1bff13f001e2b079fc1eba071e01c7a071ec1c7c0b62b86e0078b81d21079c41de8077a41d6f077841df2073fc1d70078d81ea206ac55cc1a3c073ad4f59f15d41ca156056d565063bc007ad41eb6078c81eb8078a81e7e07ae418a02b706367c6bf07af01e2d4f6079c01de7077a0fa01d6e077801df0077c41cfe075bc18e6075e41ea1101ab0073edab01d200c1dbb06cd0193072953f073c42071dc1c7b572072801a3b56c564063b80073bdc901e26063b4007ad41e3007ad81e28079f01eb706ba92881841dba076ec1e2b079b81cf3068bc1def073e01dbc636067dc1e24067d59a81dfd001e2f07ad41daf077a19e329358ec1068ec1db77f406ba0007ac01eb107ac81e2d07acc1e25079e41eb41d03fa781eb7076dc1eb8076e01e28077e81ae74f1635079ac1de2073c01a2c075a81dea077b01deb063858dc1cf5070ac1db9073d9df01d7b073ec7cc187b074887d1b344081ee1074b41d2e0679819ed075d419ff0679c18ab067f0007abc1e2c07ac81e7807acc1ebd077dc1aa8076d8187b22f067c419f3077b018a0068f01d2784db53a041da63a8068f0007ab41eae07abc1e2a07ac01e22079d81eb177a068bc1d226c197e60207ad01db4078941cee06e841ebe067bc1d670779c1cf31a3077d41ebb073e0187e2c1d25076941a302fb068b4c0678c1b6c067901b03001eac07ab41eae078a41e21079d41eb0779068b9a065f41eb3078901ced06e801d66077981de7073c81874074a41cf7074a819e2067f419ef075c419e31870ed9848041da31b2061b0186d001eaa07ab01e2707ab41dff079cc1eae28fd18076c41eb2076c81e2206b841e65073a81a26075901de4077981de5a87b76b041cee070901db2073bddd41d74073d07b01874073ec7b54181e7f07ae81d26067e81d27075b819f8102067d41e677766a2061c4186b061a8007aa01ea907aa81dfd079c41eac076801c6a4af581eaf078801bf6066f81dba073a01de20778c1cee066fc1af7073b41cf3073e819eb
  | 29 => 0x1076b81d3e076bc1b746f5531b60b041d72772060cc1afa5aa079fc1cba5a9066f90fc007bcc1ef4071f01e7007bd81e6807af01ef72f50a124407be81e6b53407ab81e25074cc1e260765218041f2606d841df8067901dab077f41d3b0648c1cfa0cb8548041a77064a81b70079c41d3773c075bc1ead074f01e3606bdd4801cb3072d81cb75b057b766072f16819c0007bc01ef2079b41ef3079941eb907bd0207e181df7079a14c41eab078881d30069b01f2406cfc1dfb074e41921074d41c6b073e81e7006dd81d36076ec1d3b062edbadb9cfe1e068c81d6166f068d01d3a66d7bd6a1001eef07bc41e6c07bc81e6407ae01ef3081f45077d81ef7077dc1e67075a54c19d01d2f069ac1f23075801e2a078a41d380f2064819d81d347b6077e01af5339072b81d39074d41d6d7b57bc068f819f4068fc007bb81ef0079ac1ef10798c1eb707bc90e01f0406c941df5077d81e6652f069a81f22074dc18ff077dc1c6906bd01d347ba076e41d6c074e48c48c81db3081d626b4068e8007bb41eee07bbc1ef0079881eb607bc41dbf07b0c1ef407bd41e65070ec1dff569075ac1a2307c841b3c078a01d360769c1d33068f19e01a24060c01d38069dc1abb081abd7ba1be068f41a2b1bd06ad1ba81ab656d001eec07bb41eee079a41eef079841ef0074b419b307a081df3079901d32074b01f20076941e27078981d35074dc1d316e76e61e2062d0fd018878c1a2e062b87cc1de9079ec18bd6e96ea6eb6ec6ed76a001eeb07bb01eed079a01eee079801eb407bbc5703079077c81e637b8074fddac1a67078981e27078941da5074b01c666f1074c41db6074d818b6074f41d62077a01d6507599bb80194c9c1481ea8062ec1e34068b0007ba41eea07bac1e66078f81eb207bb41def0e20690cbac1ef007984adc1b687b600a9842041d3c077cc1e24078881da20759818ef072a41e25073a41c30301d3f2ac07589bacd062a818fb6e1381ea6078c8007b9c1ee9079901e3c07ac01eeb2982e9075078fc1d6c07aa01d61528077e01ea20749c1da0077c81e23078841d300768418f8074b01eb3078901e6706b881d2d065c41ea3678074c8193c4f6074e41e3506a8c19a5203081bf6075bc1e72669077b58cc1a6d073f18d16a0007b981e6307ba41e3b07ba8ba01d01aa86a4077e81e3e07a841a62063d81e22078801d2f077841b6c4bb075b53a5c881c6162e078dd9f41e30065b86070b85001ee507b981ee7079881e3a07ba418ec072998ec1d272e707306a9c01d88481078f01e7f0698018f4edb6219041dff077f41c2b06da41e3606dd81dbe0eda838059e41d69078b1bfaa36d5281070f18a4007b801ee1078f41e3507b919841b81ee7078e01e7b077f01d2906dcc1b66672677078a81a25
  | 30 => 0x41a3623d07ddc1ee8065d418b806fbc1e62078f4018c84c1060c819be0ad079c018ad001f6e07dbc1eeb07cdc1f72077076b836e58a010c5210807b661da410fedc48041881ea71c1e6571b078b0606c90310842013e5061ff13660a81070ec32950201138548210a04007d941ee207da01eba07da41b81bb4073c01a37067064061dc1ebd741c7b068772062a04e818a92f4001ee107cb41b41d29078d9b07bf81eef06bf81a3c07a94007d8c1f6407d941ee007d981eb807cb01f6706c6b9073d41f6a079a81e6b07aedaf1eb1a6c1c364b806f881dfc06d901a4c072dc1b620658c1a3147706d94d901e33732081ac1a2f067e418ea063078d41881efd001f6207d8c6876961b04196c547610a041e602fd001f3f07d801f6107af01f6207ad01f2807d8c1a01e65073a81db907d981eb706bf81bbe077e01e6a1f407afd5078c41dbd071bc1af2078d46069941af906edc01d50c410c19696b4073c01c314b306cfc19075c1b3d074f8193e073ac1a2c06633f329610a04007cf01eb107d82ea1d9241073ac1eb33fa2e5001f3a07cec1eb707cf41eaf07cf818c1e60073941aed078c01f6107ac9206ee41a2d06bd01ca707ae82073b05069b84181ea8062078d41df8301dfc2c007ce41f3a07cec1eb607ab81f3d062064fd2b81f6007ac5acb72a58e4106edc1b37065b41e25077d4007cdc1f3807ad01eac07cec1801e3d073881e2d069ad8801f3e07abcf06ed9906bc5607a943f2a1601cafed9a04800db6350570763108041865edb3109041df4972b31b07b65d0e41c5d972a04007cb81eab07cc97061c41dfc072e41deb3c6061c81939065f71765d281441923ed97319041b3c001f2b07cb01ea807cb81ea007bd01f2f50193006cb1fdc1d7506cc41ea30fedc88043fb71601eca943904036e6081073b01eb206fca1daa52c10fed988041e36066fc321d42013e3ed96439041ab6077e53ecab41abd00c542407176e52811819f9076fc1e62247061c81cb3ba8761906ea1d8e41060c7b6d8c641077b0196d064a4196c327610a040079e41eff079c41f20141cad072b01e74675dca9619041cad759610a041cfaedb6109041ca6001ef807be41e7507bec1e6d07b841efc2fa0a638918207bfc1dff078801e70078a41e2a074e01f2c06d9c1dfe067a81832075c81d69074f01db1078cc1e3207584806ddd7841db8066fc1d76066981dbc06bf819e607a8c19a90678819e40678c007bdc1ef8079d01efa079b01ee007becbe4294d20507bf81dfe077fc1e6f538078a15cc1e2a07cac1dfd076c01e22078c81d60076c4192887cba6a041b7506bcc1af1074f15cc1d74075841f2806bf1bc41dba07a841cbc3fe0679019e00688c1a38060fc19e3064b8193e6bc06a9c19e15754665aa09bcd5d95dd5e15e56b01d62001ef507bd81e72079a81ebe07be41f26065a01d236f3079fcbdc28cb18307bf01e6d0f807ca41dfb6bb
  | 31 => 0x41e2b076ac280196407fc41f627630a10a3071a4d327651a041971062b0607edc1e67073e44074f02a81c2f0f11ba0a4078b8197b066c41ba5390ff13654a814765798ec13c007d8c1faf0ef0a00a9540805cf9c8c1827001f6107ce41fe80ed5eb07cf01ec1ff54860ec072006510304310c420107dab1365ce81ed9751904007efc1fe007f841f3c07f8c3a01ce207681cd5ce01d81eeb07ae81b3f074e97069881cff6c1a6670007efc1d6707f801f3b07ccc1fe20e706fb818fc07c901d7f07cd81d418e70788c4066983078ec807fbf65f94ec1541eb820394906ceca2cc34007ce43941e3a073b02cc1eb2074bc18e7063d4007eec1fbc07cc01fa4075ff6df98ec107f87f98c82410749f6dff9ac1001d6007cd01f2c07eec3801e3407cbc1b81fe807d8483c1eb2972b51b042f94c9842c106ccc036d9541edb651907b6d44241076510804007ed0294c07ca018ef34e06cb8f001faf07ec01fb107cb01f780b8063f01981eba06eb21258ca81061ec39c19721c19c1e8190007eb41fae07ca81fb007c881fb10b607ed01f25726070b36db94ec1079079e42bc18f3301bbc074dc3876963b042b41d01a39062e4007ea81fab07c9c1eff07dcc1fae0b32fe078281fb107c89c8c2841841db7068d5c901e41c2907be01f3507a073b41a2fc4d972a043f2a1201074cafdb9a07b65d4e41d97e65b041fb607cbf994c8641fe53109041b21db6fe5b04007e841fa207bf81f6a07e942a9be81cfc075a01e2b32a2f5001fa007e841efd07bd41f6907e902a4a101ef86f9073ec1d6700b6325042881afb328b9876490418e643d06ce0ca018b0073e8888007df41f7e07dfc1efa07e801ef207d981fa10a648706ae41dee07e941ef56f6501cf80759018a407ce81af97a6070b819a57777bc0779dea8400a8724041de106cd9406ed59e81a627ae33d583f2952017019c28d116c50007de81f7b07df01ef707bbc1f6307df828c1be90619c1afc07bc81c81e418327a315e9d016f0fed95804ca0036e54810a0060cc1f019a3001f7707de01ef407bb01f6007dec2801e7d074881fab301de8077c41f7e07bbc1b81bd917a06fd81ea2074d81ef7541e01aab079719801ee506fbc18b16b2062076dc18cd281fd844806cc41db17661281181f02141f21069b818a807906dcc19e50628819e4066841e8007dd41ef207ba81f7907e078dc1d20076a87b96b041eec06c076068062981dc018c40c106dc019e2062c8187f068065f81ba3077001eef07b9c1f7607b063078bc1eea06a0647c1d4188180184007dc41eee07b981f7507a381cfc06bfc1ee9069073062d418b4781d1f0628c1801e33061062063001f7007dc41ee507ce41f74061b81db0072
  | 32 => 0x1076d81faa07e881ff60a0c44da61d842410a0cc1fa47a506fac48c1cab07cdc4d01f6920e12f0ac076dcb8464eb3b61c193114282506eb01fb307ed41f3e53e542631b04193d07bb41e6606aafb6d94e4107dc81d94ca0100282807e94282c131075ac1ea60ff37c0a0914e98801ae20028270a0a01ff00aa122063d04811a800a098282707e8c28290a0a84bc1e660a60a0b5dfc1fad076c41ca5075cc1d69077d0de81f04a03bc1db8065dc00a094282607e881fee0a0a44b850a0b01f7d77e0fd07bdc1ca407cc01ff307a8c1d35070881f620a08418bd242068b41cf8063c81dec07c941aaf4680d4844941a3a06ae880028240a094282607e84282707de41fed12d141eba77d0fc07b841831068e41db606fa81967062f03067e8ecc192a1f90c543280418be06399d84282100282407dfc1feb12b06e90196677b7fc077a400a0842822076a81f7e07dd81fea0a0944a8282807de5de81ca007ae81f2c07cf83078881e7e06e841a7a07aac2832078bc1ba4075f0187b00874300419646a707af418b0078d41ee276606ea1d801b81b7e001f7c07fa0282312807bc43d81e2007ea81aaa001e7b07aec1d6107abc007de81fe61265f506ed03d15d018b8001ffc07ff41ffe07de41fff07dc41fe50a0804942d01bb6079801f41b36079d81f2307c901f74775061942cc1ae210010c844107c981c3b081f7b074c01d76077881bc1d3106ddc1f2707a9c1cac060e81a23060a01d6e06f841ceb0a03bc0678c1c34581e600bc6f9123060b47b02842d039c2c4007fe81ffb07dbc1fe307ff848c2901e7406cd01f729876219041eb207c901f7906d06b06fd819f9081c8a0e5001ff807fe41ffa07dd41ffb07db41fe107ff04844c55b01b3207ffc282007dc1dc43bc1e67ba96219043f41c7606b941cea06e941aa1069f018a706aa12cc1a6c07cdd6ec1f651998c20ff07bc82d01fa207ca0007dcc3fc2e80254c8010ec46b529610a054a032148201001f6f07d9c1fbb07fd83ec1a6507880025cc8812a807cdc1f690e807df0197806af42d43e4007fc01ff1075e41f6d07fcc1f6507ee41ff40f9069f81a41ef6075ec1e81e6a06ad81ff707da039c29c3c41a3f06c901a81f41c6f07cf81bed1c1ce3062f41ef0064a802ea15414ec060bc407af81f2007de81e6c0a080206ffc1f3565306707ba9a0f76c1b6d71d79f001fee07fbc1d7707dac1f6307fc83dc6065d81ff507d98295c074ec1fba06df41ac1a8198e07ba4310c82010f5640075d41f6907d841fb507fc03d41ebe07ee81e6a073f11074e01f640e30a31c1d3f074e82b41c320649550f4563fe63219041ba7144001fea07fac1d7307fb01f6707cfc1fee0f3
  | 33 => 0x45dc3f44cd3c49c160a1a15981d7006be9507d071b91c01a6f06cf400a1b8286f07fac1fe30a0dc2872177077ec28380a1d41fe67e7141c6b073b41f2707afc2070071541b23079b41ee700286d0a1b81fea17652c067adf999a02a58ca01dca96490400a1b0286d071ac1e6a0a1c81b660028690a1a81fe607ef8286d17207bfc19c1df6077d01fe1161069e84bc4b83d85b14a0286207e98fcc1f26070893dc1f2b56507b881f2706bcc1afe143f81b200b21872000a1a028690a1a81fe507ef428310a1b05c41ea9078a5ef83ac1ebc06cbc18f706fd4fe94e0286f07f81f844fc58149d7941eac5a70660739c5acfc818fc069c01de4070841d3c0a18402a1d10107c901de24f507ca72365d28113107afc4c8380616e06bec1df307c901afd3f6c5db74a043e82bb17650a81fe631090765398ec1003bc59419a0071c44d800a18028610a1881fbd07ed428290a1905a41941eba0e10a19c1fb87b9138501cbf07dacb07f801ea0204284841e217b60e34ff3ea07f9c1dbc06fe5b0a0b8283916307c07bf4183a07c8909d842810c54208043a43d04a83984a439c1965063e45881a6900283d07ee8286007ec828260a1845984dc1d30141e7d07ed5ed81bfc134139074a01f6807890bc81de80974fc3e713b07f901fe87c1ae8163066b81def13f3b1160070e81aac07cf41aab069a058400a0f0283d07ee4283f07ec428250a1805941f2e07d881de710286307ed01bfb133076a41cbb07bd41d272f1075fd6527610a053e8f944e5613e0e9070e01f3b06bc81bf167b590c64153106806b905801deb066ac2833077b01ef70e60028390a0e81fb60a0f028220a0f45883e7661d8641073a41fb07b106fdc4f84d01dff0748c1de32ed139481dea4f7066a44d800a0dc28380a080283b079dc19350a0cc1d2a073a000a0d82837076fc1fb30a0e41fab07ffc283a13f10283d07eb9ebc1cb507d84307ad028320076542043d41ce62c4ec1dfc138077801c321365a906b8c00a0d01fb107ea41ffd0a0e04f58b01beb075dc282207eb04ac1aee5ab063b159818ef3a8137001fb007ff0283713c064e01fab12a0a0b01f3e081fb307ef81f6406bb41fed62b0028320a0cc1dbb07ebc1fa70a0d84ec1c3807da0283907ea9eac4a43a41ebc06af41cb1076b4ea5590ea93c4ef01fb907d90413507abc1eef0a18c1e6007bd01bba0a0070081fba07e06607de019ba063881c82ac1cc3f800a0c4283207eb81ffa13a07cdc1baf0a0e03a01cb0075f81c61063841ffd1350aa06f801943f418fe0e7067c713660e81001db807e90283314196107e9c1ef1079a81aaf00b65270451761800a0b4282e
  | 34 => 0x54a41bafcafed5a0729ff9ac13f20f90c821080755398ec1c8d542a0400a2b428ae078d828af0a0a828b00a08828760a2c46d85941c6707bc419b207bc81f274428b40a2d428251a416406dd01bb867c07ee019e7072a8282d18f064c81bfc06ff43943ec1feb06fac1e20061f828e20a1e81be2063bd892a36e568146910b06dec6d3b6a5da410a1bf136a4a81005a86b51981ab407ea400a2a828250a2ac28710a2b06c41fe70a2e028a113c0ca9628059d828780a2bc5f85fc1f644ab072901e320a0caa36e5e8106e881fb71458c1f751c29060028a60a29c28220a2a01ffa0a1b828a91ae076c01fb82428ad07ff45f05f4767406e801fb00a2d41e300728828250a0fc5a832a58e0107dcc1afe070f8036ea0810a10a2d03fb6a20107bfc282d06cb45fc1c7706df92a3176a52811a9eda96190469c00a1fc28a00a28428a207fd028a30a29828a707fdeea5d9241076e94f50a000a1f4287e07fe81ff20a19828a11a678207fd5fd85d0192c13d066074b8fd41d6807ea068c5e41e6446c078a019a2078b8317b1a0441c7a00287c0a1f41ff907fc428650a280695d0a28c1ff47f51731c1b63064ac1cfb081ee006685398287546b07bb4fcd6b82827294ec1b90981fae0a08c007fe01ff00a190287f1a470407fcdfd01c3a17206d88192a175075b81e62075981fa607afc5dc1e2633007fec308553a1a1425179076078b0282646a00287a0a1ec1ff70a1f868c5d45c45ccfc52ec1b253ee0028790a1e81ff60a1f028621a212e07ba81faf0a281fc85c019f3073e01c781625ee5fb078ac1fe717b13e066ac287246807cec28241280028780a1e4287a07fd41fed0a1f06841e397ee4210fb062dd90a1fc1ff07f153707f981b3f070941cf742207af01c31073077d019aa12d0a1c5207ce81df31271631640028770a1e01ff407fb0287b1a007907207fbc5b90854d8fb85c81b221703eb4b80028760a1dc1ff30a0fc5fc287d7ef073d423c6075a40077f81ff207fa8283e0a1e45f8197a070b01b3c060ec192456507fb45b0286e46407ae52fd6d05e0282007b981f320d48c1f3706bb41ef207bb81bfd0a29838c1a62103c85f76df996c107cc819b4001ef10600a1bc007f9c28761200be07fa93d028a31754e407bbc1ef00028710a1c81fee0a1d01fe60a0e8287517a423281b3806481584287807fa5fa85a01c260fdb988045a81e3707ad16bc1cef1730a2845b01dfb081e2206afc4d4286943f07fec1f2d20b1784000a1bc287007fb01fe40a0e0287317806cd81835063f94fc80a1d81fe77e816607acd6b85a41cee07ca01d3a07de85c85ac1aa4071b0316d067805d42
  | 35 => 0x10a38028fb220141ec28fe0a3fc286f1ee1ef07cdc282e0a0887e838db8c1a77073d02877073edb6549041d3207fd819f406f0a3bc2834074cc1b210f4072c0197b63b071952807d81feb07a9429c292d074801da1087f831a45ed06eb41d220028f70a1c828f80a2f87f81ea20a0b028fd1ec072cc28aa074a01bf106ed81cf607d981cb106ed59b01a3612306edc00ba1f8122073d000a3cc28f4079f028f50a1c028f60a1a028bc0a3dc7f019f8072a81f6d0a3b01dca0a3e828fb0a1ac7a81807ec1ffe1f61a10a1cc19c1b0187e075065e01bfc6fc101fe1070a028e00a4a0d0978c19a25751f71d8074945841d260a3f44fc292406fdc80708150028f2079ec28f40a1bc28f50a19c28bb0a3d87ec28230a0941bfd0a3e8286a1e946a075a94d418ec071801bee1ec0a29c7b840b4071e85802830070c01c280799403b65d41063886705001e790a3c8286d0a3cc28650a3d07e41b6806fec1ca70a3e028681e7181f690a294025d08810b1071dd4cc4f428eb07ce81c244c28bc0a4909081c2d0798840638036800a1ac28b70a3c87dd6f8197d1e562dc8d754a041abaed75319044e028fd0028ed0a3b828f3541be753d52e56d0028ea0a3ac28ec0a19c28ed0a0fc28b30a3b87cc19ef072841c2406e0a3c428f20a18878428e30f25c1bf561ae41ff51ed079d41a6a6fc0a09de06fb41e76063071e01c3906fcc187562f53407ced6f08cc2921481a7d0a3fc3e81a7e073f41bab20206fb8287f0c1be6514b54f028e60a3915b10ac28e869b642a1d7000a19828b21f2079d96d47818a1fc1452e0028651f1070ac1f3a1bf0953108060a54c6810a0f17216c8d752a0428f5d798ec1001e6c0a39428600a39828380a2b028e71ec0a3d01ff907a99006fb910a3ac283b1ba0a0ac1df1a9b753a047941bee0c1bbe0a1dc025d0801079b81c6962012f065c01fff06ffc00a0f47a418b85230d6b819291b706fc0196b07df95890842822472bfb5e813c607d1400799c28e00a0ec28e10a0cc28e21e700edb75041a828e50a0d46d04e828e712b071950dd9468107ff94f8ff4c07a375d398ec1c8d742a0400a2e428ba0798828bb0a0d828bc0a0b828a20a2f47881966068801fef06f9028f00a38028e10a0c46c01f77071841bbe0a3b8193e5fe127141ff70828ea06fdc19685f8067e41e66071dc286e073b030a38c1984d800a2e828350a2ec28a11e1078ac1be3071fc28e01af0e4062a6a6dd5281073a8286c06de01e645a35f67be0c84208053ec00a2dc28320a2e0287e1be42f5270fca988041feb0ca9828047f028ea0a2bc28bb1aa078981a660a3a13f81a6707fd828680a2c428ad
  | 36 => 0x1742929079a428a907d95e0a49c28af070e09ec1f295757f516a0f9075efb658ca410fcdb6fe3b07f8c842416ae51518c8681759321a049ee1daa4ec12766e0ba93209041f29759641a041ae7416320a07b6a58a41a96b21b05d65042810c54108049e03c49e41f2a00297007be429720a3b429730a3942974279975b32b0401d948810a5d828e62651bb6d94a41ba97529041fe906efc28f6dc87629041b4c5d88281073a11d400a5a428e60a2f8296d2720a384980283623606567c0643218059e93c828790a3bc00a59c29680a390296a0a2f029300a5ac9c0407f84286e0a1bc28bf066c0a941da71f907eb81e7c00b6324041e7c233876b32b0418400a59028e10a2e4296826d081b930e86028bc23b0a5d01ea6075a81fe107dc41bef2310a2c99d88d08c88cc00a5901eec0a59428e00a59828b80a4b0296726c07c90036e5c810a0d01c7c06c0e60a5a828ba062ec8e48e81f290fed978041e2c0a1b028ec07bb3b65886410a3a4287106fac8f42ec28fa0ba53712c074d5d64842810be0096327041d3beda9639041d7022a1dd65082810a3c6ea50c64110922a22a4acc6c11efc5da92a0400a484293c06fbc40a2c01da607bbc1e232360029390a2d0293a0a480293b260073c4293f0a2bc8bc1bf60a1882dc28b72360fa0096420047ad098c4281752931b06ea4c42410029320a4cc29340a4d428a70a3ec29360b40b6181fac7029390a4e828aa62707bdc1c3dba97539041aab676ba97639041e3e062ed7bd2e82073a81f74069e01c6d0719529028fd071b028ed00292f0a4c029310a29028f807f942cd9064f02866069841db05fa07e8094a327800975200400a4b4292f0a2a829300a28828f60a4c48d8293e76c06e80192b0a2dc2c41fa75c29350a2948901ce2330064e818f64a463f0a2e3721d8241381aa6078e801d50d4147f5ea069c81f6b4b50c36e15201101ba3273076d400a4ac28a60a4b0287e0a4b57941f6d0628429310a2841979067cc28faa97b53b041ca6345d400a49c29290a4a8287c0a3c0292b0a0f42ad134292f0a1fc283e6f61f5068e6db6e4e811f317b07ac7b6cc86411f4070a002e4c8c1074dc20a38428f10659828360a2ac1daf0a4d11e01e6007dd41da5001eac0a49428a00a49828780a49c8b01c3f0a4e87c41a350700a0e81c4292b0a1ec7e91dc1eb207cc1bbc1cbb0a1c41a281f30a3f018c40a2e0c0fa0a3dc3e42835547631a04287d829541a0428770720637480029220a48c28750a49018fe0a2a829280a1e05f80194c4c10a4a76db996c116b00fe65507b6d4c24106c070a0283e001ea40a3f428780a3f828700a39028ff22407707dd41fc50a48c28731f20a3d01a01a41a75068b47a41e2907ee01fbb073b01abf341a3c0a0fc1f6c0a4c82b028b00a0f51bc1eaa06fddd072cd0f01b17062ed75439075d394ec10a0ac3bc28ed0f01780076532045d828a20028f70a3e01ea00a3e428740a3e8286c
  | 37 => 0x1ba876290429e90729bb2a58a4176b0018819e16a10029f50a7d829722fe4bf7c29fc065b81e7467e0029f40a7d429f60a5c429f70a7e0bf418350a4941d29074a828720a7ec29fc065b4bac1b240aa1240758c1e730763208054dd886810a6fd9eca902a2770293512c7829a10a9ed7532905c1257800a5b429b90a7d0be429682e70a3ec1ded0a2fc29210a5ec286d07ff8297a0c00a59029f30a59c19120674cd26e40007ddc296b0a58c29f22f72fd0a88bb65d4a410a594a902848b41d6b973b21b054c5882c106ca800a7b8e006521304296126893b652a0400a79c29e807dc029e90a59029ea0a4f029b00a7acbc028430a7bc293f06580af81c2d2b50a3c9c0a06f923d5707d5c428f8071c81ca12e4077901fae07ed46cd90a2d01f7206e759310a041bcba1cb81ca707de01b372ee0742ed0029e507db829620a4e829ae0a7a4bb8a07f0a4f4af1da1d4a810a7e01c6f64a1c1ec86f67002d484c1106e89886ec5d030a2c08e1bdb94c842410029e10a7881f6a0a78c293e0a4d829aa0a794ba81f002d94981064d81be807a0a4e0193906cf41d02a1cc601db6e52b041b392ed07ce419a4fe521090419b706c808f01ce82362370029bc0a6f429be0a4e429bf0a4c429a50a780b941d829e30a38c29e40a3902934064d41a252b43c28e747b6d88241441dfb4c1ef0741ef10a2b4d067a01aeb076076e01b3506ce4018c80c10a2e019a0066c9cb55901cb60a1dc307fe81be40a2e82e419ec077f81ead0a3c419ef4ec07ff01be2078e41a750a4812901a7d263189881abb65cca412ad0029b80a6e429ba0a4d429bb0a684b841ffd2090a6fc29e0064c4abc1e3776b0749c1aa507dfc1cb366106f009741206125cc681417620a04321042010ca841807236a528106bd44a04c04c400a6c429b20a4b8297a2ba0a5fc282f0a28caa0286706b842c019e66f9069b1ca000a6c029b10a6c8292d2b907fc819aa0699029b7064a41cbb078bc297e0a0b819e5065ec00a6bc29b00a6c4292c0a6c829240a5e029b32b80a2841a429b60a6dc2927064a0a981ebd07bf76d884241db6e63b049e8287a00db625076db8cac100b762707b6c8424100b72130464ff6ba6676bb5320a43802d90901a75b32b04b00fe63505e884d84075e41ca807c8020a4f81aed072c828230f5078903c800a698296d135063e82879074f428bb26f1fe0029a407cb028f80a5b029a70a2d01c3d75c9028fb16f0c9c028706b607f2661eccac11c4cc00a68429a20a68c28fe0a69028f60a5a829a52aa1f7d987639054a5a0a69c29a80a3e018f927c13107d9c1c41e6b0a1b4507cac29b018a889a591c1f3227e6e806bc400a5fc29a007ca029a10a3f029a20a3d029680a68caa194029a70a3dc18f827627707d803f6e5e01
  | 38 => 0x10689018c1a360a5bc287e0a5c41dba343e01882a650a99829b6066dc1dfd3352f5071dc29e91330a28c1fb90063212041d3806ab53c8292a075c84537074e41dac067a01d680a8a9b989f41a370a7e82a723370a680ce429ec16d0c2a71849521a0419a10aa075e81b7f481b06e85c06ec2a46c9b9930a7bc00a8ec2a3c07f902a3d0a6e02a3e0a6c02a3f364078a02a620a98c29b3066d0cc8286707ae81d66075e42979501bb854659752c602a000a8e81fe30a6dc29af0a88c2a3e3630f478296b076d828b807ffc2a2b0a6c819b33312f176c12f07ed41e600a3cc2a6eed6210904376c7819ff0a2b1b06f981d270698c18b70a4e89e41ae92b22b33252b5e652109041c41bb52b70c1f13b9b001fe00a6b02a3b0c29af0a2d02a683bd06ed085d9428106ec53b01b6d001fbe0a6a82a390a6b4aa85074217630a054858c2c122b4e922a4c00a8c81fbb0a6bc29a70a7ec2a3633b0a58c3b161c29aa3297640e80a6f4ad029bb6d8c2412a636e764417630a041bc8a089c20a2b93981e36402a64068002a2f0a8c02a310a6b02a320a69029f80a8ccce17b818700a58029ea0a58819f8062c02a360a8dc29a7066a0c981d320a6e81fb236c07ab81f3d066e8417c074e9bc8bf14801ba212b07ca9b652a045881982a620a9074ec5f85c02ab5d78cac10b3002a2c0a8b42a2e0a6a42a2f0a7d42a3033540186d0a4f4286c0a4fc1da80a8cc2a3406694c8cb8c19f50a6dc48428710a8941fa70749cda428e9101d610a2a81eab066dc1d370a7e5bbd3f42a6106dfc1e8296f06df0af81a244419f20a6ec1d28075a81b6f6b5532760b046a46a8687136a4e810790a6f41ddad000a8a42a2a07ec82a2b0a6982a2c0a5f82a2d3320a29838cd0a4bc2a300a8c429a13200a8e82837201e2f3660a8f4707aa02967066d01d34db6ed5b041ba56eb4f9ed521090505d9428106de41cc0354c94106dd721354ec12b6067a8007eb029a00a7b0cb01f6f0a7d1b0bd1caea5dad8ac133f4b806ce65ed94a812b31f41819e7068ae5ced4ac1c4db93a0418a423f06abc9e0bac9e765f94ac15400a7f429fe0a7fc297a0a88029720a7982a213265c2dc2a240a8942975065d8c801c01c818c2e0abc1d5dc019f50c432180419e20a3e81cf80c1fbd065c8283e0709019f60a2e41b3f068981d27201e7b068081d780a1e81f770a1e49d429a62e82763ce0029780a790c901d760a7a419e62f3068c02ad4a41ab62ef06af8a9018ca8c00a7e829fb0a7f029770a7f4296f0a78c29fe3231ab2f407bb41ae70b5302a210a8882972065cc1db92f607b94180ce01bc1fe107e06107207e952bc28fa2c28ec074e028b7187161da58ac17ac
  | 39 => 0x10a9f82a7f0aa8029fb0aa842a673a7072b029b5061b41bb87e60aa942aa63350659c1979075e47f1f947f42a3b1f40a9ac1d5fac2a31002a7d0a9f82a7f0a7e82aa00aa84e9829697b00aa902aa53741607af16e0a8982aad1250028250a9f829f90a9fc29f10a9942aa03a5061ac21360a0542aa40a7d0dcc28272683819610a69c69c1bf506c36907ef829fc1781f61c2ab00749c1a82a2707c002a7b0a9f02a7d0a7e02a7e0a7c02a7f3a40aaac29b207698186a13507f502aa20aa8c29f3372068987f85b0f0a4d1ce81acdf98941b01a05e9c99cf9381fe03e01bee0a0a8481ed81839121d64e32b04025d4481770517630a0432144201002a780a7cc2a790a8fc2a7a37f128079ac4c01e82aa80a9f8db4db84d42a211f10a8b44d829ff1f50a8c018ed13a10282d421630b04315086010a7e47d028e4002a3c0a9dc29eb07cf8dc403659141216430a07b650c241002a710a7b02a720a8e02a73378060f831290a9dc29e736636707fe82a7f0a5e81e6c0a4f89b41e2436f0aa8028ec0a7e87a81cfa1ee079902aa1074941d6b441bfa1ef07a8b6a798ec1002a6d0a9b82a6f0a9c029e20a9c47bc29a4071a849c1c42a740a9d429e5762075dc19f806bc9ec81dbc0a499cb179c1fe007fb01e6d101be0a9b732a041bbc071b0e5ee2b30988c1c7a725078e42aa113f0aa8c00a7a0dd0d89d881b76078882939002a6a0a9ac2a6c0a79c2a6d0a6fc2a330a9b8dcdcb44901b9eb82a720a788d84e9c29235f4482078dc1c7829f841e3b0a89c28bd0a8dd7b01b257610788400a9ac2a6c13c072f448c2a710aa81ad01ff80a7f81e210759559c1bbe002a680a9a41ff10a9a829e50a9ac29bd0a8c42a6c3710a5e5712206c2c2a6f0a9c029e006784cfdde829f313d0062103041fe636f07e94e075f019f207b982a34079e42a24079e86142a7c082a750a9c41be4481be272a06edc1bba002a660a99c1fef0a9a029e30a9a429bb0a8bc2a6a36f0a9dc8f829770a5e01cac0a9b42a6e0a6f819bf33d0a9e48f429f113b07b941f7407f94196d1b3075c41d6a076d83075cc18271a817a1fb5d4c24106ee1bfc00a9982a677300a6d82a6c0a7e42a38001fec0a9942a660a6e02a670a9ac29bb2b84c2890448edc988e81bb65800a9882a630a99029bf0a99429b70a8ac2a6636b0a9d81ead00952120429720a5cc1dbd0a9a02a690a6e419ba3380a7addcc29ec07ac01d6407b801f6f1ae075b01bb406ea86075b86c468c20b5442f520e70ae545d400a9802a620a6f42a630a990da429710a9a019b9337135076bc1bb007eff98c8424106ca45f01820173002a3e0a8fc2a600a6ec2a610a6cc2a270a988d9c2974
  | 40 => 0x42fd6a029250a8cc19a477a2c1afa0a4819941eaf06c8428370a0d819650c00aae82abb0a18c2abc0a8dc2a2f0aa8c2abe3e30709052a60a8c81a33073801fad0a3fc1f285ef66306be5990283908283506f841eae0aa0a7002ab90aae82abb0a8d82abd3e20a1904d81ce55ee0a1e81a2f6620a1a4e902ae03b15b30a0e0e9420cdbc297606acc297b364071a419800a8d42a2d0aaf0f842a303b00a813d3bb0a90a513e1b716856e07b9460643ac073c41b28002ab70aae02a2c0aaed9801bf50a8bc1bff072fc29a400283f0a8cc2a7f0aae8efc1da70a480a882a2e068bcec01f2407e8429e13b20a8d8ed021429b6073f8c24182b002ab50aad82a320aae02a2a0a9f82ab93be0a8ce16590a810769428fe0aaec2a2c068b4eaceb02a3407ac4994eb8287b07cccdf42904e4ec0283f0a1941829060d81804e82866281ced3b606ec82841855a81835d97e32b042a3e3a706c8c00a8bc2a270aad8eec1da307ac429b20a8a81a2b20296b6b3072c81da0002ab10aac82a7a0aad45ac2d429af0b6069dd5f82ab81882829a007cc0287807fd0283c081e7e3853000aac02ab10a8b42ab33b9876960b041bec068a372a58241074f0182200a072ec00aab02aad0a8a4ed57843142ab306894297b0a3d81f2b07fbc1e79241cba002aab0aab02a280a9d0ed01be50689028725e00a3d41e780a4e800a89c2a730aab8ecc2a220688c29b53730a8a81a740a96218041b400aaa02aa90aaa82a250a7f42a710aab0ec41f7b0a3b429bf0aabc2a2006884cfc1ab163107c9c1ab57bb0a5d4196b072c81b6b06ae96e8cb9520c8681373068e4cf49e000aa982aa70a88c2aa90a9bc2aaa3af0a3c02aad0a7f819ff3a00a1b41f250a6c4e8820a898196f7fb074d0dbc1b360a5d429a60a5e1fb829a70a6a400aa942aa80a9b82aa90a0dc283006efc29fd3a70a6941f707b8129002aa40aa942a210aa9c29f90a9b42aa83ad074f82ab80aaac29ab0a6b029fc067f41aed37b33b0a6f5ed84e82a2f07c8c293d07b91fec1c247b707aa82a72070ec2971079cc1b3f0a5c81ab906ebc29a7069bc29a506c06cd028f715ee0bb42a33fe62109041afdc4d953a0765798ac137d36d37b2fa0a3ac1ffc0a4c0292d002aa00a7f42a690aa90ea48c4be819f90a3a8be4292f07fec292c002a7f0aa802aa10a7f02aa20a7d02a680aa8cea029b6076a829b7071f0186e1390a36040a6d4297d7f2069dc2901a650aa982aa70a7dcdd8cd81fb4175075e829aa07ed429ff0c296c069a41d78075ec297f0a5b81cb87280aabdf95f901e6c09fd81b3a0a9b02ab40a8f029e20640a8b83b41d41be21fd1fe1f50760ee0a8c83b1ca40
  | 41 => 0x10a6ac29fd060c4607bbc1de32a667c07ffc20c28710a79110a9f41bf9075801ee7073c8287d075841da80778028a4071f5bcc00abc42af20a9b82aba0abd4fe818d8981a6a3e80640a2e0798287c6e00a28800abc02af10a9b42af30aae42af43f91aa0abdc1a693e70a1bc1f6f0a0f4182f07c801bf707bb41c770a1ec1c7b0828a23bb3b53bc0aba429ad2ab0a6c9df92072802c81ce90a4f800abc42a6c0a9902af33f8073d5bc01eee0a99c1a68076f429a8073bc00abb82aef0a9ac2ab70abc8fdc1bf307a941ab406df56ec2af53e56bd1e40a6f01f6d6660a9e42861075982abc0a0c43002aef0a9a82a620aad82af13f60a4b41fe106f5ba102a653e4062e41b7c0a7e0182c07ba8a859dc1ffa06e84b0a2d1fa400abb02a690a9842ab50abc0fd41bf107a8c1b7b008543104694f8829b96ba07090780186206fd8286a07ae01efb07ae81bf407af0cc82b400aba82aeb0abb02a3f0abb86903b81b0b0a30d6dc2af10a9881f6907ef81af25ff0a2ac1a6067336d7a96740a9c428b80a6fc282d081801eb7070b4297606b1800a8f82aed0a984fb02e47a02e9dd000aba02ae90a9942a3d0aac42aec3f12793e21a206a242842aef0a9801a6107a9cefcf901f67601fb30a2bc287357d7e42e27a73e6672102e05b45b820a9bc2a73075cc1da26e8073d800ab9c28700a9902aeb3f00a0a8ef85e82d41cf5076872365d6817f8502cd5f000ab942ae60a1b82a620a8e82aae0aba4fb85fc19c607e0a98c2aec0a8f41a3e3bc541f640cac41ee20a5f81d2b07aa802150c81541e6b0a6cc28630a3e429b60a09c4d01ef406fb41eb10718c1eb3073c99981e8183b32a07ad400ab8c2ae40a8e02aac0ab9c292317d0e75b0065070d02a610aba82a3b0a98d33e907d88eb03ac1cf80c206fe828215793eb42007d002a3f0aaac2ae63eb0a6d0ee42af40a9b41d6d002a3e0a8d82ae53ea070ec1d270a8e4ee0dbc297a3e9073841fff6632e37b8073bc00ab802ae10a8f42ae30a8d42aa90ab90fa41e41885e83916b440ab9c2a383b73b8401f3f0a5e429eb1c1ebd079dcaf89d0f819a833ba07ecc50a29cef01ee10a207380286b075d81dae441c6b6e10a0fc287207bc01c233a5074bf65f98ec10708c1d2d3b35e50a9a81b2f002abe0aafc2ae00a8ecf9d7cc1a340a0e81e77068dc283d07cd81be51800aaf42abe0a8c82ae10767c5dc3842a3534cfc2b426660c2a800a8e42aa50ab80f94ed81faf06ea42a34068d4ee01ebb6ff0a79c83a50a8f01a94002abb0aaf02abd0a8c02abf068c4cf81d1d175
  | 42 => 0x107c07b075c5b075f820a69828ec0aad01efc062a800aa942af14310a1acffc1ef507bdc1d36061fc18c1ef906a0ea002b270aca028b00aa902a7c0abc02b2b4301e112b2430a9fc1aa007b98ff8ea429b30a0c82a3a0a8c83dcfd028a22a92f30aa9d6f08c920abcc2ac32a596010acd828682220b10ace81db10f40aac449800ac942aa20a9e82aee0aca50b86fc4a4d1c2afe0a9f4ff028210a6c59f018370aac01e287e415abce9c3d44071b43c82aac097bd6ec1b7507cc81d3e0b1002b240ac942b260aa842b270abb50b41d2a0acac2b2c069f4fec7d41fa3077fc1aaf0f17e7569071dc183f0b0063842abd0a2cc1ebd06388a882b0a8c2b49e82bb236a5681002b220ac8c28ab0ac902a7f0ac942a770abac2b2642b0a8cc2a343a40aca42b2a0a9e81a7b3f9060d02aad060d45d8ddc28301612fa2f946f5ec12e06ab41fa1073e429720abd83809bc18640a9d02b360638c1c6b236078bc9c89905f83d86a000ac842b220ac8c2a7e0ac902a760ac950a86ec49490a6f82b280aca42a79069e97ac4b41fa006ab02971077f41ebf06be41f340b30aaf02aa40bc082b2f071d02b2b071c41c7e071f000a2a42b220ac8c2a750ac91f8c2ec2b280a9e03ac2b2e071f42b2a002aff0ac802b210a9f02ae80ac8d0a06e43081a780a2a81e7b063b828e6070981bd8d0287e002afe0abfc2b200a9ec2b210ab9d09c28b01820ac942b26069dcfd4f8c28790abdc1ffa7fa0aaa429bb12a5e8077e81f7d07bfc2a35002afd0abfc2a7a0ac802a720ab982b214260a2bc6dc48450ac942a75069d8fd0dfc29b60ed1028783ff078c4f88f8c32a14601070d83a4182f07fe1eec021c84810aa99a941d2e17807ccc68029c6841d340a206dac49c296b0a3e8196c0a8c800abe82afb0a9dc2ae30abf908c28a5069cc28e16a306ce439c1eee002af90abe82a760a9b82ae20abf508881b30fd082a71069c828e00e90a1d1a881b3807bb439800abe02af90a9d42a6d0ab842afc4210a7f828a33c2c471b20fc07a0abfc2a7007adcfbc1abe06e9c1f770e85ad0c2af1008743605b981abe0aa88f0e407cd16b5a841f241740a3060074c0f8c1b673e2074b000abdc287f0abe02a730abe42a6b0aafc2afa3ff0a0841bfb3bb1b00fa06f88b88198de02a6e278069b028a82210a884fe4f8c398a9cfc02ae20a9d87c85ecfc8417c4023fc0a12a00aca800aaf82af91af0f9071981c640a96528042a740e206c0aca02881ee9002af50a9c0ff01cf9061a01a6c07bc8ef000a9bc2af50a99c2abb0abd8fec90ab1ac0740620a9a81a6b3e906e845
  | 43 => 0x10abb91e81aea4680a5c01868075fc18b10a5c41aa6066ac00adc82aed0ab942b74479068066b01d760aba01ae90a5bc28620a8a41a69002aec0ab902b380adcd1e019c2ae74660a8a018e6061981fb4069a000adb82b6f0abac2ae30acdc2b724770660a98c5d82ae64652ff4ac1b407de16f85f545d882810f706f981864063901fb2fd643290400aba02ae00acd02b6f474065c18b4192206ea42ae34620abe818e20c2b2406eb52a46c45e81d6006f910c5882c107ebc00ab982abe0adb51c81cf95819660ab851802a2b1bc481b665c1c74002b680ada42ae50aaf42b310adb11c418018ac5fe07cd41963402ae006b850fd295bc81bea0a8846ec1a610a59c3082af70a7d1906d9428e3075d818bf060fc1baa0ac854073e110a8a800ada42ae40acc11c01ffe065ac1ae00bd0a8f0292e002b660ad9c2ae30acbc2b6a46f0818aa5fc0aaf90f828710a388192a4a35fd1b94605bc5bd0a99d189340d1c00ad942b660ab882aba0acb82b6946e7589c29fb062a57ec2abd06af90f41b724a25fc1b80a99828b910f62207fec1a6606ec01bb5073d4283806ddc29a10fca5380418f9430071e8fe83c4fbd19029b30a9c41bbc1c314c42010729000ad882b630ad902abf0aadc2b2b0ad991ada00c5434043ec29f70aae41aba43946146906db86d31765ce815350a9b4652fc5d943a042a50c601075dc1d370a6c81bae0a5e81be92fa0829250a2e429ad2f807ba000acf42b3e0ac991990a029211ba0ad910a428ab3a6d94e62b042e800aae02ab00acfd1913201ceb0aacc1ab4567069a429fd0a2d765f992c1425426002b390ace82ab60aab82b220acf5188187d5ef064d01f760aac41ab24314765f03029751ac0a8e81cb500b9743041ba82028a90a2c96b841c282a0a2b01fee0a0ad08c314c860107fe508f17660e813ec002ab20aaa90f82ae4064e50b01a6d1b990842410758b6df992c1070f800acc82b330aabc2afb0acd90ec28ae064b42aaa4292e30a094283307cf0282407cf42ae1069a800acc82aae0abe82b3543a241deb078a41a3f06aa81d3f0a2b428ab85a972a042823064d02822002b2f0acc02aac0aa902af80accd0e02aa706aa02a3a07cb040c1cab0729c1c662e40a1c5794b9485d90281064a400acb42b2e0a2d82aaa4361428790a1e81aa60a2c428fb0a2b4287f0a9b01f3d0a00a2b01fc00aaa42af50acc10d441eb0a7f81adccc2aa44230a2c07b01ca400db961042ab6ed96409041d7d0aadc00aca42b2a0acac2aa60acb02af20acb50c878c4b4b1430acc42aa106a8908029b5074bc28340a8f01c2e3ee07fd02a342ab069fc2aa907c9908c18ed0709c2a2942506ed81da30a89c1f390ace82ec2b3c2bd0acf909c28ba
  | 44 => 0x41b320a591d8c29a00a4d400aee02b350acb42ba10aef13842c01c2862d0c2b360acc01b314af0a4a820ace1d881fbe0a4c960a58cab4296907ac000acb02bbb0af0a98428fa0709c2968067ec2b2f481df00a6fc19b1114901d34002bb60aedc2b330acac2bba4bf0ae066c42b2e06cbf72a58a411281274c2a32402be60a78c2b3f0ab84aac19af0a4c02ae83472d8a81a3f142be90d4881c25074c81dee421650b0400aca02bb70acac8988a019b022b077b07c65d2d4ac100293a0ac982bb526407edc2b292654ef0a7b150d886c1002baf0aec029380ac902b780aecc29c29740a9c429eb1b71210ac9c1d3f06dc432634ed1f51e7064dc2be3081f2d069887941cee002bae0aebc29370ac8c2b770aec92dc2970071bdae41fbe26107ed09942b2606dd41b764ec22307994fb418300a9ec79829f52261bf070f91e909c00a4d82b2a0ac882bb14b60a50aacc1b6f070841e2507ecc2b254a40af842a240a9981fab17606bcc1af533a0a7881ced84a952a04196d0029340ac802baf0a30076422041c2c07edc2b220a9b01ff86600a7945d41d27002ba90aea82afe0aeb419a40ac876db952c10669b950842411800ae982ba70a4bc2afb0aea82b6107654380419a00abf42b2c2b00748419a30780a4f18ec2bb91a5521640b0400ae8c2ba40ac802af80adb02ba74ac07b067c02b710a2cc2a210a3986ad0dc197e07507e802afb06bf11ec1f7006c9cfe41be1718b9106ac02a3240772d0668428750764218061e590a8106ae4287407dd41ac1da90a3f01bab46c068fcfed1b418b6dbf92c1d97e42b07f9084241002b7d0adf82afa0abc82b660ae852981d41faa241c46958a02af506bd91d42870101da50a3e52ec78c1ba71ac065e81db60828fd068c06fc1cbc0a3e144680689c7469068f11c479400adf02af94a56a723306bd51d01e336819247428f90a6e3b65d0a410a3d919d19800adec2af70abbc2b7e4a306e63006ee41a3d0a3d82af206bcc1f6e5fc0c2a330a5e772a50a41069941a24076c800ade02b790abd42b614a10701a04700c18965ef06fa029b4072e5b0c54318042aa4477002af30acfd1fc1b96638551b91d819730aa8c18f96429b2063f800abc82b780aba82b3e0ade51f81b41a4292706a881d3d20286706a9c2aed06bb8293c7c2a2e0a4801e81a6e0a4941de45e50a5d01b7f502a76002b760abc42ae90acf42b7847d0a0ac38419780abb01aed065c8293b0a9a400adcc2b740add42ae80addc1d79065b820abadbf419710a1941aab0ac8800adc82b730add02aef0add91ec1a829fe075e05e81f7f0aba81aeb0a3b481ef141da707df0287e06f882a7f0c207df41aa706fac18b2100
  | 45 => 0x49d4ac48c81f7b074f08cc00aff02bfd0a6942b790adc42be50b0814942968603b82b7406dd53cc29693b20a7a819fa07fe51149881ed1fddcc292b0a78c29a74f7078f82901e6006a961da50ac1839421a04ac4320c4201002bf80afe429a10adb42be10aff03c029643429660adc36db90ac126e26c067d4286adb6ed4b041bc1e49bbb6d0ca4127b508424106e07526d3c03f6e5013a414bf91da61ed0ec123306ff08c1aac2c262c3f65ce010a4865d750ac1002bef0afc02b6c0ad902bb84f806da0296a0a6d81fe3472987b42b041b7b6d08641002bec0afb42b690ad842bb50afc13d420ad901b650a6cc2967075a11bc1c2b0bf07f8000afac2bec0a5d02b680afb82b600aed02bef4f40e30a5d82b6a4617f20ad8d3881e2d071b42b6b0759fb6d9064106fd028271620abac40064210042afc3b52f40aed43d81982bfd07fbc28f9092bdd80297b07a8c193e077dc00ad942b3d0aec42bec4f10ad8138019e6075901b200bb0b20addd9f82a4293c4b34624b406906a06b002be70a5c02b640acf02bb00afad3c02b660a88c29640a6cd68c2b3f06d812f92fc1c370a589cf81bf10600758c1e200aba02e81859f41d950a012f11e60630afe81fec0a3d81afe0add42c0293a0a74b14604b2067068069002be50a5b82b620ace82bae0afa53b82f42b6340406cf92f01a29342bf90a9bc1e700a8f029280829602ba06cb41e3d3c2b65073cc2a210aa9c1ba7070e41d751ae06698dc81d2500296d0ace42be80bc482b3c0a8814881ba61fc002b380af9c7902ae40acec8848e08ec00af88296b0acfc2b370aeac2be64eb2750ad80d0ace81b3b4b92760aeb958c1e6009d07fa02a3f235237228078d429f00adb02aee4c8e89e07e0293d0748551f7002be10af882b3e0af902baa0af953a82e428f10a8fcc202cc2a770acfc406ce92e02aa30ad841a2f7e1ced8ac16f52b5069a429a70c8321804296a067ac1cfc0678800aef82bbf0acec2be10accc2ba70af8939c2d89142b3c0acd81b374b5181fbb23122423323608f06d882a202740a695eb429690748079c1932079b000aef42bbe0ace82ba60af8539820a3a02a7f06cd829a40a4e029ff077942a691ff1ec0621f2002bbd0ace42be04e50b40a59c28e76a60a9f824b42281e7068a81ba71eb26c074b52c129c1852a089000aeec2b380aef82bbf4e41e44b20a5b49c41d2c079d419e0002bba0acdc2b2f0aef938c2a77142b030acc92c4292c067f8222d22f2207645760a6981a64066dcb2320712af270077cd5073e42ba80a3a87bc1c07a5f074ac00aee82b360acb82ba20aef5388296a0a4ac2b31
  | 46 => 0x10bb077ac2c620af802ba0069982be90c1be238ec35d7992c1002c6c0b1b42c6e0afa42c6f0af855d41c690a9e18742c730b1d01be5563075dc28eb066c44e82839a9b742a048ac1dbe002c6c0b1b45881cec93b642a042c7106b9c2877002c680b1a429f10b1a82be50b1ac2bbd0b1b15c54282c6f0b1c02be006f841cb153f642bf70699828bb077903859d01fb707dc428e73eb0a3901ba00e713b3b5068d8025d4c0107b0e10a986a5ed0ac10a1064a41bf3371076e48e438c2c7a527640a069d6d0ac106ee0ed0e9803f991410e6d75e42b041b3235d4e81c9d753a042bfd068061e418e30afcc2c65002c3f0b1802c610aef02c620aed02c280b18d5a04dc1e682c80b1982c670aedc1bb8536537413cc292a07eb8193f0a2f8f88cbc2b760ae881e2706dc42c743f0539129067f54ec51201e70a4c4a0a8b5a1360e106a0be132517640a041ada8c0350c9411e7c85d43b0400b0ec2c3c0b0f42bb80b0f82bb00b0902c3f564133072f47101e640b1882c630aecc1bb4533068e4c0abd029777fa0a2e819a032b06cd029b60adc82b7e06db428bd0b1c02a6306da50c9d82c1067e1bf03e81dea1e20ec53a0ed0ad9c2c2f0aaa81aab13f1e4a85d64b042beb3b80afb0ebdc002c380b0e42c3a0aed42c3b0aeb42c210b0f15844c01e61102c3f0b1802bb006ec490ad8c1fa7067ac19380a2dcca02bb84620adbc1889f82b7b078802c6d3e90b09419f60c1c281e00a4a81bbc0ec7e26fa0a5d03a828ba1e206782165cc68107bb8bb800b0d82c370b0e02c390affc2c3a082c3d0b0f82bae1c2b61064d8ee42a24442d42dc2e400b0d42c360aea82bfe0b0e54f84b42bad0a4836db90ec10ac8790c84241006432304196506fe418732b37bb0addd4b82925ed943290429231e0002c310b0c82bad0b0cc2ba50afe42c34539128122502c380aea01ba9527528070d829f12b32ef0a7d42b220aeec28fb0acec29f72f007a8c2bb90ad841ebb2b40a6ecae01b723ab3af182bb00af8c2bbc06bbc3e82bbf0a7f3176a0e810ef48452feda9649042b3b0aeec29e57b80a6f829e0069ab6a7992c10a9f43e82bb2001e6e068e01ab506e002c2b0b0b82ba00afd02c2f1232e6079f82bb40acf01ee55280ae8c1b6d0a3dadb6e4a8127027f56850ab8a881aa100b921305d4e486c1065a020758c1e6a0a6e81e6c4ee2312bf07afc19b00a7d029b8068982a429c2ac00b0a42c2a0adf02bf00b0ac1e302b40b0bc2b7f182c332b50a3c9ff94b94bc90be0aed2ea590a41a96b64b046d0c59082810a5ed94209042982ba8002c240adfc2c2552b0fa0ac759431a042c294f9ba9432904e8000b0842b7c0b0894a02f48e82c274f707b83176a4e810029a60adc82c210ef082b750b0b418af0acf02a7a0abf9b0a8ac2ba727226352c
  | 47 => 0x107fb81932068e048560b2902ca5002caf0b2c42c2c0b2c82cb35b81a736606bc01fba0b2dd69842fa07b802cb400b76470428bc0b2e0594b902c382be3e2077c0bec18f12fa0af2ba002caf0b0a82cb00b0882cb15b61a50b1a028600c2cb50b095690d902b660097310042cb13eb2028ba2bb068d01ba5067b01a630668c00b2b42c280b2b96d01ea0069e41c760b2cd688ae81942aa50a8e81a68839541a0530b206a002ca90b2a82cab0b0982cac0aff82cad5b207507a341ac1882cb00b2c41c225a00a5802c380a7941a3c0a49419ee0a4a01fb22429b407ff0fd81a770649c2c660a8e08069981a750b1f4c0abe41ce9077c81bf70b0182c64068f819e506980a44b0b298fe3b6dd0a41c8d543a0419cfdf55398ac12242b5068b81e7ba9b743a0419360b2a800b2902ca50b2982c210b29c2bf95ad17c441c01d42cab0b2b01ced068dc1c283ee390c42b01fb46543109041cf706cb400b2882ca30b2902bff0b2942c6b5ab17a06e0730b2a42caa06fed5e419e70a4841c2d07eb41bf30b1dc19ad0a1bc2baf0b18419e10779000b2842ca20b28c2bfe0b2902c6a5aa1790618029380b2a02ca906fe95e15e429fc064a0292006a942c210b1b82a7b0b0f41cfb067e0fd81aa6067850801d7f0b09cfdc8b82af1421002ca00b2842ca20aff42ca30b1a56a41bec0e2060fc2ca70b2a01bf90a7ec19e50a3fc1f7b069b829c77270a80b0cc2bf30b294ff819313ff542760b04fd41a3c0a8b82a7917d0b09419bf002c7e0b1fc2ca00afec2ca10b28969c2cb25c206a06f402ca50b2981bf7065902bbc0a3f429ba0abb81ef2069b029a907fc41bec070a080e0002c7d0b1f82a260b1fc2bfa0b2802bf20b2856985d5606906e3c2ca40b2942bf506fd81fa60a3f01c280a6e4cc41dfa069ac1ff05ac070fc9a109d9428106cb4b0097432041c280a30bd0b1c00260c8c10aba82c2d064ac2c7f002bf60afb96885c7b5d50a4106ff15bcef019b4002a200b1e42bf40b1e82bec0b1ed6805bc2c320b1fc2bef07380f84206c841c39073accac1fa70b1ad09040029ff0b1e02c790afac2c7a062067082c7e0afb81f7f0b1a81b2732a1569400b1d42c760b1dc2bf20b1e02bea57e16de654329043941801942c7b0b1f01bed072f55ad0841f7d0a3cc28f007e901b253e1073a02a3f10f90edb5d398ac11f1002c720b1cc29fb0b1d02bef0af9c2c7657b16a7818c2c790afa81beb5690a3c428ee3753263bf070d02a3dc8d743a04f84ecf5d394ac13742b4002c6f0b1c02c710afb02c720af902c380b1cd5e1b0602110b1d82c770af9c1be856607de028ee066d01bfa0a6ac29260aff8ef01a3d077fcebc1b73070ac2c240a9a42c42c2c0a7fb236e4e81068e8513b
  | 48 => 0x1071ac2a685755b80aae42a7d002c6e0b3d57e81f3f071a81f60077e02a7c002cf00b3c42c6d0b3cc2c650b2e42cf45f91e807bd4307be42c68071a579c2bfb061e849c29630a7883f129840aac4dcc2c7b0aadc5c42a7b242f428ed07cc81e2b07cf82aa20a9996d800b1b02cb80b3cd7e01f7a0a8c97982c7a0c00b3b82cf00b1ac2cf10b18c2cb70b3c97dc7990ec2c2506af41ef70b0c42cf60b1997942a7907fa5be818780a5841ff10a7803e8407de42c7907fb65d6d0ec1a75b43b0429770b1882d2343c0b4842a82e45002ceb0b3b02ced0b1802cb40b3bc78d10b0882af50b3c82c630a6d82bf61220a4f81ae927a079ac3fc036e508176e50c8641074fc192a0b2f8d6270d7b02d8183dfe43219042b391690acc91e400b39c2ce80a9c02ce90b3a82c3c0b2c02ceb34de82bfe06ad82cee0b3bc2c3f37b0a9c82bf20b2cc28e41e2082cf746a0a0d82a3d6f60a39c2b38002ce80b18c2ce90b2bc2cea5ef302cf80a7a428ec4610b3b96f56f82c714655e30b9115ec2aa3ba9410904818314c82010b1dc39c00b3942c600b3982c380b39d7b093a557500c5324042cea0b0e96e9880394ea82c75a92b41b05d64c8281edb410904c9904281002cbd0b2f82a660b2fc2c3a0b3802ca60b3857986d430b3942c35070d96d019790ac9029a80e32fad987629042afe37207decdbd6e029af0aa8c1f2f2f40a99c2b2d2e55b72290a9b81bf426b0a9ec2b01af8002cbb0b2f02cbd0b0e02cbe0b0c02cbf5e41b30a70ac082ce20b38c2c33070d02ae50a8fd0f81a200a4e8282a0a8e93ac28ee0a3a4292e078dc3bc1e331ae076078ac197e078b800b0bc2cbe081cc2c3206c3345f806adc00b2e42cba0a9882cbb0b0d82cbc0b0b82ca20b2f57886c41ec1c82c680a50aa442ce00b3842c31070c97dc2c0bf0cb8bfc29350a4e029f507f88cc5098282c0b1a97b21b041e2b0c2cec2fc2f02f6071e8aae9d2d4ac13ba0aa88eed09c00b2d82cb70a8fc2cb80b0cc2cb90b0ac2cba5bf3690afec2cbd0b2f82c2e070bcda81c7d0a4d41a6936b0a09429f207efd08c71029e10b0c4308b941c2a3f830db45b4b0a3902cbb002c320b2e56f82c3f067d41eaa16c5ac0a8981de0002cb40b2d42cb60b0c42cb70b0a42cb85bd1ac070e02afb06cf82cbb0b2f02c2c5ab069ac1f6b06dec28029428f1067e42b6d06eec1bad067d019ab002cb50b0c02cb60b2dd6f06ac2c6e42007ef83082cbb5aa36a20bf82cb80b2f4ba42c3d07edc1fe03f52e33e7077d4c8018f62ff0b42bf001ea7064d0b841ff0002cb30b2d01a391220b2e419b20b2942ca6002cb20b2cc2c251a83f407eec28230b2e09101c34081ea52bf
  | 49 => 0x570b4e02ca9072a98a02c760b0f05a029a41aa062ec1b2f73d073e01eb113d60296e0a41655320769c9075e543219059b86b02cb043b0c29af081890e450abbc1e690ae841fea73f0629c00b4bc2cac0b3e02d336380b5801fa26261018a60b2e828ad0aa94293f002d2e0b4bc2d300b2ac2d310b3dc2d326374a80b4d42d366250a5b020b4fc1fa10c18a50b2e428ac0b4e02aa453e0a58400b4b42ab60b4bc2caa0b4c02ca20b3d82d3163622507343647a47b0b4d42ca5624532641b0428270abac1e650adf41fe60628c2cb70a0adced4dd906817c18029b60b2842d6247b46d0e90640f8d75e43b042d3f46646547b002d290b4a82d2b0b2982d2c0b1f82cf20b4b58c88841bc1daa06f902cea0728c30c842013c4f01c3606c0b4bc2d300b2801ca16660b0cc80b2a12e58882a370abbd8901c241528aa5ad52c100b5423042c38081c3e0b2c92a42d36002d250aab82d270b2882d280b1e82cee0b4a58b81ac1f784f10b4b42c7d5fc061f02cb04300b0982c640bf0b18c2aff072bc2ce27340a18400b4902d250b2842d270b1e42ced0b4a18b41a81c6c0b0a82aaf4ba0b4ac2c7c5fb141a2406a981b300b1c81b270ca8308057a40210c081070e8293107dd42a320640b2b4c1060b2f429701c2c735a1002d210b4882d230b1f82c760b3a82d2562a1f90670ab881c775a4072cc1d6012d0b1d02d280b1e41c7a0fedc38041c380a4bc1aee0b1b84bc2c2c06206084297f294842a7b0a8c30f65ca810719c3f2a0e015785eaed97549042cb80a5aff950c2410b1b55ec00b3ec2cfc0b1c02ce40b3fd8901841f240c2d220b1cc1d7c0a7982c260a5b81af9079ec1c330642108041b55f44b97d029ed075c17d81c2c78eec00b3e42cfa0b1d82c6e0b3882cfd6221f17ca182302d200b1c41c725f05f10afac18703af4aa5f30a7b02ae00a5e029e40628c4c0296c0ad805e97d429eb0aa902a3c0a4a1ca02a6f48ee92bdb5ae0a4a41a7b102c675eb0c00b3e02cf90b3e82c750b1b42ce10b3f18847c1e0aae41c6e57b0ace8b242cff0b1c01c715f00acfc297712f0a5ad8d82a3b0a49dc9c2a6e074dda0ada56b429280b19a5cad06c106f8035e9077f97895c578c5e365f90ec13c00b3d42cf60b1c82c6a0b2f82cf95fe1ed06d8c2c6d071b82c200a5a01af30af883884859398cc5d82c754a656f2231245e00a7f82a70002cf40b3d42a7d0b1c42cf70b1a42cbd0b3e07b01c721c50afec2bfc0b1b02be40af984ac29670a8ac48019c1ffa301935082be10e1072f0d07d885d448d29400b1c02cf60b2f02cf75fc082c6b071b02aa50aff869028f04a9078b800b3c82cf30b1bc2cbb0b3d97ec2
  | 50 => 0x10b5dd9f09ac2e418ddf81df50ac942b7d0a5ec2d7a0b3ac1cec66a66b06dc029f20b0b018eb0b3f9ac54e82bad0a9d02aed0aebc2af063e069bc2ab10a29d8fc2a6e0b3848e98a02c6e665002cef0b39c2d3b67b26a0b8062067a02b3107aad9a42be306ba42be40a6dc1e7d0c98000b5c42d730b3b82d740b3982d3a0b5d59e89a42dc1852f82ca84bf06d801df206bdc2d790b3a41dba6680abf02bab0b28c28740b3e02da10aab429f30679c2b3007aa830af881ae86790a4b55f42da80a6902b200a5fc3b41dff160e643209042c3d07ba88f82da54a907bd000b5c42d722677d9cd0c9842c10b5d8297c0abb829a157e002d6d0abd82d6f0b3a82d700b3882d360b5c59d89942cdd3028294760b5d42ce566406e0b290287806cec0194c8c1422063902cf70b0e42bb30aafcc6aa5760b4b41ce60650b5f01d69071f81cfd073f81cf766606e66847c37c141ae3077982b660abec1aa4081cf0118bd2819d076800b5b42d6e0b5bc2c42d260095432042d720b5982d3f0aeb42bba002d690b5a82d6b0b3982d6c0b2f82d6d6722610af073b4287406ce02bb00b5c02d710b3859801a91f52cda9c1a690b4f82d20073e81cb11050b4ad3a02d2d4bf1c00b5a02d690b5a82ce50b5ac2cbd0b5b19c49802b82cf624287306cdc50b5bc2d700b3801a520afb81b6d670ba97219041ceb47d069c91ec2d3c072bc3210c2010b4a2a35d52810b4a539034bb002d640b5942d660b3842d670b2e42d2d0b5a19b42a942c29fb0b5ac2d6c0b2f01941b300a0fc2af34e20acf938c7d92e85c3da92a04d06dd82d2766b002d620b58c2d640b2fc2cb70b4ac2d6666b23a0a80b5a42cba072ed8e429e10afecfe02ced062e818b90aea6e5d4ca410aad01c7967f0aefc2d2f0b489a074f81ce5075fc90a7e04060803067f41c2d0a9882b300b2bc2c3c399a41e6c2c3214c201002d632370a53c1daf0b3e81ae80b3982a6f0b4c02b7b7ae0ade41db307780b071c42cad0af941aea07ed01c7206bd589c00b4f82d3f0b2ec2d610b2cc2d270b58999c2902b210b5942cb6072dd8d5f0aab029bd06006ccc1b61141af406d8c1c6b079a41ab50afa88bc1da00aae42baf0a3e01856e18a969ff9908641d95e64b0488f0f654a810addc28f72598c00b4f02cb70b48d98ca0a3cc29f1072cc1b3e0b0bc2b21002d390b4e82cb60b2b82d220b4f59888c41fc90aab02bef2b0076902d600b2c41cb2692075981960075ac29b80b2e5ec01c6b076a42a2c0add41d78076b42ca715fd87d81b38625538210a054dd842815ed63fc3d982a05c9c00b2c82caa0b4e58f82c307f40b2b58b58f7b6dc8641437610a053bc3150c201002d310b4c82aba0b2b82ca60b3e82d3563a229077
  | 51 => 0x16a70b2d42b7146a46c073b02b35525529142d36071a41e2b07b8c40add9ed530acf01be617e09d6b20b39c2d6e0aead1c98fc00b6ac2d260b6b1ac83bc3983a81e2a0b6c5a846b2ea4c8641002d240b3f02d700b6adac09fc3b41e280b3fd9fc2d7e0bf0b2c82ce46a76af2676839000b6a02d230b6a42d6f0b6a9abc9f83b02dae0b3f99f82a714676a40afb50d8842811eb074759430a050c549069400b68c2da40b6942da60b3e02da727b0e917218d0b6a82dab0b3ec2c700b2d0283d0b0801ebc0830b6cc1e2806cd82af60749c1f01ba8060002da20b68c2cff0b5ac2da66ab27a069073ec1ba7074982be43ab0ada42b2d002da10b6882b2a0b3f82da40b3d82da56aa2790710a6e02b330a0bc1ba417010b0b6a02cf9073e82b2c0b1b82cb20a0ec2aee0a880297e56d06207ae82b6f0d9855d9a9c1af50acc81ef2065c01ba67150d842c1002cf40b68c3941a42c250abc82cf76a70b1e82d6006dd000b5f82d7f0b6842cf30b6889d83901b82c3420216d0b6942cf60b2bc30abad13e50adb15cda98f902cbb0759c1d22066077fc2d750aee08bc2b6a0acc07002d7d0b5f82b260b5fc2da00b3c82da10e306d0b2d129870b6902da50b3d55d02cae0aba82aab0b5a42d240b3e09e02dad078881b30342be4072bd69c00b5f02d7d0b3e42d7f0b3c42d650b681a9460b68c2cf4073d4293b102ae90b1a420a5e42a6f0ad8c1cae0ac9c18313a60c1eb70acb800b5ec2d7c0b3c02d7f2730e10a8b02bbd3c2cf30af882cac6b9073fc18c00b5e82cef0b5f89c8380e8d9ed90b3c82be10b2adae01cfe062002d790b5e82cf60b5f02cee0b5882d7d6a22710bf069077e82ba162b0b60b3c41cf26716b72390b2919e42b670b2988a82b2b082b650aecc2a2a67a0ad802b24002d790b3d42d610b5f1a841a02af40aca01cf10acfc2b23002d770b5e02d790b3d02d7a0b3b02d600b5eda809bc2f419cb0b5f82c7e0b5fc2c7f0b3bc1cf00a4d99b99bc1df806bf428720b2c02876063bc2d2242d0b2a42b650aec42bbe0b3c82af16b51c2b22060b040a7d99fc20aecde88a0aa8de9019ed0b40b29018292280b2f59881eff66323823e002d760b5dc2aff0b3cc2d3f0b5e99fc19802d90d010abd42da60ab842ae20afc99b429a50ad8c2d636790a6ec19eb0b20a6e82a675fe0a9a17f42a3762b260002d740b5d42cf10b5dc2d3d0b5e19f49b02e81902da5077d42d7b0b1ec2c7c073b59ac2b610a7cc2cad063b02cff0a80a60b5882b620b2c42bae0a6e82d6b0abb82bb00abfc8f42ab20c8942b26082b240ab902ab30aad000b5cc2d740b3c02d760b3a02d3c
  | 52 => 0x16b60b7c028e20b5e88ec1ca60a8f81b720abec28e80b4e81ca40065437045914ac1bac52c0b0941d32072982db36fc52e5200aee02d7bfe64329042b6c0a3e45c5017d0a7c05913f126296e50b0bc2a754f94bd52e002dbc0b6f42b650b6f82d390b6fc2d310b781b94ad04882b121d2c820b78c2de40b4d01d351ab0b3bc2be90a8ec2af80b2a42d2a06ea850a4ac2d7d075982cfa4704e7075f81e312400b6ec2dbc0b6f42d380b6f82d300b6fdb904842ad14b1065e82de20b78c2d33074d1ac82f02b360a8e81b6e4700a3902af75280a3982c223428f9076ac46f90748c2da80b4075982d7807c901bab0a3dc1d2f4fded75219053b81d81d54e54c01e026db881c82c2c002db90b6e82b620b6ec2dbc0b4b82dbd0ff2350b3e02d7a0b2182de00b7842d31078f880a70b6b9b842d7b0b5f400b6e02db90b6e82dbb0b4b42dbc2b00c2bf10b6a42dbf0b7802d301a7432651b041e3c0b2918942bf10a4982dab06ae02dac002db60b6dc2b3f0b6e02d330b6e42d2b0b5fc2dba6bf0fc0a63070b6f42dbe0b4b81d2f6ad06fd428290a7902abd46c0b5841aac0aff42b360b4f5bd02d710b3a429bc0a8901e2b0af8c2d240c20b3d02a350706240a7a429e85ee002db50acf82d320b4a82d7e0b6e5af8ab4b0a7957b42b770b4b5ab02828623064b42bed002db40b6d42b3d0b4c42d290b5f42db86bd0fa0a40b5d42b41ab50add830b6ec2d2c074b42d42da90acb82a330afc02bef6216226246235ff0b606ea42dda818bb65f952c16320b8002db20b6cc2b3b0b6d02d2f0b6d42d270b5ec2db66bb0f80a2202b740b6e42dba0b4a81d2b6a90b30a0942cbe0abfc2da60b1ad1a02b2d0ae817fd8802bf96226f06210b0897f42bf50a4e820a8c42bb106e9c1c7e0b5072b99f82ae1668072801f400b6cc2db40a106dfc1d6d0b3c02db90abb400b6c02db10ace42db20b4b42db30b4942d790b6d1ae43d828060a4a0025d4d010aafc2af30b6d82db70b49c1d28077e01c775320abac2a2e6f10a6f42ba906a944d41b7d0a7882da40acf82a715bf6a96ab4bf0829fd0b68d7f518d79c1d310b5c000b6b82db00b4ac2db10b48c2d770b6c9adc3d040b5a41b7c0acf02db60b499a9428210adcd19019264a30afd5bb01901ae60b5bc2a38061f7b5d5064116d0c83208041a24782b656b4002dab0b6b02dad0b4a02dae0b5d02daf6b407b5420b6cc2d23074902865074a570b2d829a80ade58842afd0b4e029e80b1f42b770ab982b2b0ac9d40ab9c2a7e06eb82cea0a9f5ac41ee406c66b3400b6ac2dac0b49c2dad0b3fc2d730b6b9acca883c08502db20b4881d236a20adad1a42b6f0b1f02cbb0a0d42864
  | 53 => 0x400b7942d620b4e82dae0b7a5bb8af44ac2d5b407183082d3d074f9af039828380abd41ca00b6982f82b3f0b1f91ec2d700a0f81cbe0b0b02d6c0ab99c8c2da0078e829eb0b3985c8296c066075902bf20b491bb42d330afe829a10b3801ca60e70e86616b1002de40b7982d610b4e42dad0b7a1bb4af04a9a185081cab0b4f1aec39428370abd02f45c51e82d6f0a0f15c42c2b7220a7a81e380afc42c3b07c902d320b0e01fdec8195b81bb19802cbf0e6002de30adb02d600b7982d380b6b02de76ec2bb1296451020b4ec1d3c6ba0a0d82cef0abcc2da40b1f02cee4790b5b82b3e0a0f02daf0b0a82bfe0a185c842db40affc29e96e90769428a10b7dc2c3a074a41d2b0afe02d3406f981ca40a5fd7c1bac00adac2d3f0b4dc2dab0b799bacae84a183430b4e9ae428350afc01d3c0b1ed1d98c18bd3b42d6d07c841cbb475076918c88f82ae30afbd8c41e370b4c25ced46c13800b7802d3d0b4d42da90b791ba4ae02c162c2282d386b70a0cc2af062e064e02d6b0afe02d670b5ec00b6fc2de00ada02de10b4f02de20b4d02de36e82b71250af54a065f840b7982de70b4dc1d38
  | _ => 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem ok : empty (outer blk 54 500 54 0 start).last = true := by decide +kernel

end CC8

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 54 500 54 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1725 : CC8.value h 1725 = h 6 11 13 := CC8.value_turn h 6 11 13
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2493 : CC8.value h 2493 = h 9 11 13 := CC8.value_turn h 9 11 13
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · revert h678
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1656]
      cases h 6 7 8 <;> decide
    · revert h789
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1929]
      cases h 7 8 9 <;> decide
    · revert hl
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1383]
      cases h 5 6 7 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2202]
      cases h 8 9 10 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038, v564]
      cases h 11 13 14 <;> cases h 2 3 4 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3038]
      cases h 11 13 14 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2493]
      cases h 9 11 13 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400, v1725]
      cases h 5 7 8 <;> cases h 6 11 13 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_left, v1400]
      cases h 5 7 8 <;> decide
  · intro a b c d e ab bc cd de hx
    exact hc (Or.inl ⟨a, b, c, d, e, ab, bc, cd, de, hx.1, hx.2.1, hx.2.2⟩)
  · intro a b c d e f ab bc cd de ef hx
    exact hc (Or.inr (Or.inl ⟨a, b, c, d, e, f, ab, bc, cd, de, ef, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩))
  · intro a b x y u v ax xy yb au uv vb hx
    exact hc (Or.inr (Or.inr (Or.inl
      ⟨a, b, x, y, u, v, ax, xy, yb, au, uv, vb, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩)))
  · intro a b x u v w ax xb au uv vw wb hx
    exact hc (Or.inr (Or.inr (Or.inr
      ⟨a, b, x, u, v, w, ax, xb, au, uv, vw, wb, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩)))
