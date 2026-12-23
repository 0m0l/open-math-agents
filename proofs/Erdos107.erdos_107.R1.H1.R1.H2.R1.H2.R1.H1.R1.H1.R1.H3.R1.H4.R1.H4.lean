import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1

-- Credit: @fastnormal1 for the finite clause encoding and Lean resolution verifier.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/99fadacd13a361230271adf615f194aaa5de7da2/proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R1.H1.lean (via LTS Wiki)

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

def pins (c0 c1 : Bool) : List Clause :=
  [[(1656, false)],
   [(1929, false)],
   [(1383, true)],
   [(2202, true)],
   [(3294, false), (2748, false)],
   [(3294, false)],
   [(1691, true)],
   [(291, false), (3038, false)],
   [(291, false)],
   [(1931, false)],
   [(1385, false), (3038, false)],
   [(1385, false)],
   [(1930, false)],
   [(1110, c0)],
   [(564, c1)]]

def premise (pins : List Clause) (code : Nat) : Clause :=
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

theorem premise_sat {pins : List Clause} {g : Table} (hp : Packet g) (hg : ∀ r ∈ pins, Sat (value g) r)
    (n5 : ∀ a b c d e : P, a < b → b < c → c < d → d < e →
      ¬ (g a b c = true ∧ g b c d = true ∧ g c d e = true))
    (n6 : ∀ a b c d e f : P, a < b → b < c → c < d → d < e → e < f →
      ¬ (g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false))
    (n44 : ∀ a b x y u v : P, a < x → x < y → y < b → a < u → u < v → v < b →
      ¬ (g a x y = true ∧ g x y b = true ∧ g a u v = false ∧ g u v b = false))
    (n35 : ∀ a b x u v w : P, a < x → x < b → a < u → u < v → v < w → w < b →
      ¬ (g a x b = true ∧ g a u v = false ∧ g u v w = false ∧ g v w b = false))
    (code : Nat) : Sat (value g) (premise pins code) := by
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

/- ## Clauses as bit masks -/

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

/- ## Resolution on masks -/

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

/- ## The clause database: a binary trie keyed by `index + 2 ^ D` -/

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

/- ## The certificate stream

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
def inner (pins : List Clause) : Nat → St → Nat → St
  | 0, t, _ => t
  | f + 1, t, s =>
    cond (Nat.beq s 1) t
      (match rdv 8 s 0 0 with
       | (v, s') =>
         cond (Nat.beq v 0)
           (match t.acc with
            | none => inner pins f t s'
            | some c => inner pins f ⟨DB.set 20 t.db (Nat.add t.n KEY) c, t.n + 1, none, c⟩ s')
           (cond (Nat.beq v 1)
             (let c := ofClause (premise pins (Nat.land s' 268435455))
              inner pins f ⟨DB.set 20 t.db (Nat.add t.n KEY) c, t.n + 1, join t.acc c, t.last⟩
                (Nat.shiftRight s' 28))
             (inner pins f ⟨t.db, t.n, join t.acc (DB.get t.db (Nat.add (Nat.sub t.n (Nat.sub v 1)) KEY)),
               t.last⟩ s')))

/-- All blocks. The test on the counter makes the kernel finish a block before the next one. -/
def outer (pins : List Clause) (blk : Nat → Nat) (NB F : Nat) : Nat → Nat → St → St
  | 0, _, t => t
  | f + 1, j, t =>
    cond (Nat.blt j NB)
      (let t' := inner pins F t (blk j)
       cond (Nat.beq t'.n 0) (outer pins blk NB F f (j + 1) t') (outer pins blk NB F f (j + 1) t'))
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

theorem inner_ok {pins : List Clause} {g : Table} (hprem : ∀ code, Sat (value g) (premise pins code)) :
    ∀ f t s, St.ok g t → St.ok g (inner pins f t s) := by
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

theorem outer_ok {pins : List Clause} {g : Table} (hprem : ∀ code, Sat (value g) (premise pins code)) (blk : Nat → Nat)
    (NB F : Nat) : ∀ f j t, St.ok g t → St.ok g (outer pins blk NB F f j t) := by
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
      cases Nat.beq (inner pins F t (blk j)).n 0
      · exact ih _ _ h'
      · exact ih _ _ h'

def empty (c : Cl) : Bool := match c with
  | ⟨p, q⟩ => Nat.beq p 0 && Nat.beq q 0

def start : St := ⟨.e, 0, none, taut⟩

theorem refute {pins : List Clause} {g : Table} (hprem : ∀ code, Sat (value g) (premise pins code)) (blk : Nat → Nat)
    (NB F G : Nat) (h : empty (outer pins blk NB F G 0 start).last = true) : False := by
  have hs := (outer_ok hprem blk NB F G 0 start ⟨trivial, (fun _ h => by cases h), taut_sat g⟩).2.2
  generalize (outer pins blk NB F G 0 start).last = r at h hs
  obtain ⟨p, q⟩ := r
  simp only [empty, Bool.and_eq_true] at h
  have hp : p = 0 := Nat.eq_of_beq_eq_true h.1
  have hq : q = 0 := Nat.eq_of_beq_eq_true h.2
  subst hp hq
  obtain ⟨i, hi | hi⟩ := hs <;> simp at hi

end CC8

namespace CC8

def blocks0 : Nat → Nat
  | 0 => 0x11260e7301f9d6a50e81005c85cc7986cc5d46d079e597f12c1005321104014c84c1fc43219041d94c601965f43b0659710ec11a2301c0f0085324056005a46a45ac6a85b06ac6b84f21f6e5a8107a16d0dca758047fc9654907aebf26c1edbfc9b042843b6ea201ba7dc6b0401610f61621b41a11631b51a21641a31b6a87c96b046944ce1da50ec10e40b907100976500458c59059990fc0dca8580401d90c01070fedc94907fb7242410bb07000ca943069f250e810ba7538042e9d0e0185a943a042e9cca019753219069d3246c1085320804c9d90681327410a05907242c1004b45b44bc6843f05b84c05bc6886a7650c86410a81750b113112013213416fedcf94b0403659141075785bee1f65ac1b87c96b04032ea4c10dc6438040372e18140372e16010f406a0fc0ed87580402ea14815c1f21f72da81fedc929042841ba1db24ac1642c91b04707621080421484201a62c91b0616990a8185ba62a041a8016c13906c2059421d4ca01005a85ac03b6e1015f2ebe52c1fedba99041cc36e90e0116b003c44c43cc5944c83d04cc5980361d8c106a0750e000a8763043d03d43dfb5fe5ac106f0dcba88061f729a81ba7c96b050cb246c106975dc43a043b5d4a01527641a05d4aa46c1a64c91b043ae9d6010ba643807aebe5ac1004d594c0361d501edfcb8a043614ca017a16e9ce81732a91b0400bb0fb12f0aa0fc0be0fd1301375d0ca4c6c1432921b0448b2ea48641cba9319042f42fc3ea597252c1875a92b061d6a4ec10f91203ed97252c11c48048801d4c801123404821ee99681ba6c94b04180361cca01261f7196813c7002b43b41f036194e010f187b653a07b63e5ac10f50ed87380594b246c187dc96a048003983e839c3a03ef250c864100cba67041d160f2cba910904032a44c1fcba919043cbfb724641edfcb6a043b9977252810ed6538043a8007c443bc2f01f83c01ac2f41fc2f83c7fb72c241fedcb1907fb72e641fedcba907b72e1e41fedcb49041ec1a81f01f81ae1f2e5a8100cba80041a8189200dca840428c1a81ace9873219061e990e8115606d0ed542e81b81bc2d14a6cb94a042f02d42ec372996010bd0bca91cb0b042f42fc0000001f043802b41bc3852a94321906a532c2c10a0875943b041d02d6d0c842410a0a9cb43a0428400670b90a60680ba0a70690a80bb87a652a050cb2c6c10dca988041aa9972d2c1a95cb4b040372990187a953a042a5972e5281b943219061ea50e81a94cb1b041b81bd972d0e81fb432190403ee5141edcfb4b07b7ee5a8165dc43a043b594a010130a60735429c000027c1073541d029ffb72a6410a7edcfbab07fb729241fedca690428130043213053565950ca416259508641603721ce010dc875806e1cc86411ee90c864100ba945042821d6a52c10a100754340401d5090106200000003c1000002f041cc18000001bc107306000000cf041801cc1d21d690ec1a87b96b0402595141009654306590c8641fba95490402ea58c100753260773aea2810ca64380432a54e0187ca96a0510dc8728041b41afeea50241fba9419054ca506c107653280597290e811d94a506c15fd0c84241321940b06ea7d0ec187a932a0401880ca652804ffba65490773ae9a81015000005f05500000bf04000037c152597e52c1ba6f94b053edcf96b0432e99601ba9f94b05465ca94a0650c842410dc65280437194e01075210806594c8641652a91b041d4c8201fba9109050ca442c10000000fc1000008f0400003bc10cba98807faea4641feba949050caa46c10ca94380432e90e01f94321907aebe52c1
  | 1 => 0x11e1b95ca4b061ee54e8100998ae88d4a9caa0aec032e50c1ba9c94b047ea1d6e52c187b943a042f86d2a59506410b600980a80a84a8bfb61da4119200edc85046a449803721c811b726cedcfa9b07ea595241008e88ecab49e88f0ab88a49ec8f49f04806d03cc6fcd0ec16c23f26100c965504d0f438f0f616d4028c8ac3dc7dc3e32a5952410b4ba9dc4b072ea552410f2fedc40905506f952c41b06597106c187a952a041d94420107d951c40b05caa54681008b88bc9b88c0a887f49bc8c49c0a8c2a029160a91602330aa06f00c9653043a0fc965409045de597292c10a8edc6549043986987f01807bc1f038c4fc39c032995c10e70e806b0630b7281cf294c86410eba538043073008752404c22207b00994191caa50681ba5dc4b04032504c1fedc41904022126027426122326227523412a0a7c965419045a8010c85412240b41fa06417ac964109041ffb710c6411e10a60087324054067ba6dc4b0419c01f91fa2391fb26d1e823a1fc23b26e0f207317e06f387f87b80372e10100dcb80041cc4ac1d94820127217223f0f02390ec1211e6285b83b61ca0187a543a061ed94a81445861ee94e8110898014c808126216f26a87ba43a043f45c86f46f05cc49c5c4022f26323023123c532a91b045b45b85bc5c05c45c801ed22d1ef1f022f167122108c85c83fc7c85b851a9188dc485912c2448c720c2c01ec1ed22c1ee2601ef22e1b12661710620670fe1f11bc120341a448836194a01745944802c45b02ca997252c100a6522046942e994a01139208b449c8c83ae9ca010eba52805953246c1654c90b041c6e97252c11f772a541a04c3801e22352221e42232365469801d948811e61e80ba752805d6990e813021cc82010aa0a60dca7280431f00e60711b81f30754108047188008b87ec7f0ef965409046fcc9504281321540b07e5904241087210805ca9906810089c873a652a069d7252c10dca7380402231f01b21f11271210d87528044946abe5950641327541a0401ab1ad1ff17a1ec1ae1ed5c5104c060bd1b01c036e1cc10be1c1f8a16f244883f028c3802d83b02e04a836e9ce010ee006a07a07f05dc7a46ac7a94965a94b044b002a1d94187ba96a04296196a52c107813e5948641c965219043f01a03c03d87bcb006844d86887847d47886907d924c18c7ecc345987545c57009653504a1323f10c84241c963219047a801d8c8810075324043b8a50017b17c1bb17d1ef16a17e07430d1f5185804802b4680f16b0af078282c440ed0bb007532204021d4d41005e06e05ec3c996a50e811f10ba9438061daa52c11ba6c59597250e81
  | 2 => 0x127133a341a8bd88ec6848e0caccb0cb87fca806e1913d1a3207b4a9c8e889836994e0138823c2a423b273276247bca10dabb6be5ac12781ff36f1721611681f116e16da7dc43a045bc7d81985c003763633643773651a037e16200c84c88d84c8cdd4bc0d88c90d8cdd83b44847dccd4194cad123332632837d1b35154cb98dec8d592f1ba9c41b04c2351f923627a0dcb83804794798a8002ea0c81135220caa46c118021cc98126d08d9cd844f05e802fc33b36f2fe33d13832f007653205e00ba8750478c2e994e011621aa2c5909c48b05989a4300cdcce0ce44cc5acd88cf002f62f736933636a3372f933836b26813a32a68ad098478c5c4bf0bf86a091be1bf1f617313b26413d16326a33b3601f11321e913f00bd4bd8cd4bdcda4cd8be0cdc2f43a46c03a898038c4fc28838889cbe8bf03b3b6bf26c14130e400fedb70438911370e40fdba88044f931b10e41bf55400bc4bc8cc4bccd94cc8bd0cccd98beea6e592810a0506a4888bd4bde1f6a5a810a2edcfebb043faea201feda949046a8882ea7b12c1eba940907aea552410b30a6ec4321904025500c10b30e71ad00c9641040325504123ffedc64907fb7152410ab0b11791a2327651a042c8bd86bc2cc5d3254c864112b0ae2a30b012512d532c40b042ca9f714e810eda7280402bd2be2fd2bf2ac2fe2e02620b006a2e21f106c2f110217613906d07a0701a317b2370a717306100af0bf0cc0bf4bf8cc428840a1ca43219048d42c402ba26f2bb32d2fa32e2a92fb2fc32f2ee27013b2c5f04d828c28259690ec1a963219049d81c3e90c8641a432109044ebfb72864122d1b30e1edcfa4b050cb286c107226b27fcb9fa4b06e53286c12bc2fd2e70bf27e448cc02652b12f032427f2f12b33252abfcba94905f0096533041adfcba94090498c032e514116f2a0cba421904025d4dc1170653941b072d0c8641732941b047e501a50b30ed8718061d690ac123d201d4c4201ba9c43b061ea4c6812bc2ba2ee2b80b0b65c43b0488c9b89b597724e8106c931c40b04027e2be2a02f22bf2a12e02f3120fedc439044c0e2a22e906724acc4ec8e7b6ff12c1cba654905976d0e81edfba6a04998027827a2ec26727b2ed1ba27db87c43b07b7eea281129ba9fc4b0402742752762e82632b52772b62e1547e419c9e49ec01d94d010ea1a70dcb9680477402ea50c1cba941904a8c8c87887a03d05f18ca506c1fedb9490436e58e01009b0afcab0b808ecab4ab83a09cd500a9655051229a95321907b7ea628123b
  | 3 => 0x116033813f36c2f417000de4ee4decfb4ee8df0eecfb8e8c2a41882ac2f4df82b0ab49cc333e3f52f526f2e487dc43a04bc8abcbe403773783b73793eb3663b837a3b93ec6450bb3e41f82a937c37d23d2f30b20a538bc42d02988c87e88b4d2360a41fb1f90fb22a409903a1cca01062275069262ed9fc4b048b29f650e812790b71f31751b52221b600dcceccdd4f9cd88ed0dd8ed4af87fcf807d0bb42dc4d523632a537826c27423a2f40a61362a82f22a712207536a1aa2a900cb913049d20cae46c1341d83108f8029d4d411f700dbcf8ccf8ec0dc8ec4f90ec8ae8a84faca947f47f89e41b8afcb80036e3ae3e23af3713b03e33b32b93bb37437608ba09a4edc8d4bbc32aa2611b11b427836a00f84eb87e87ecee8b809dc036c3ac36e3e033b3ad36f3ae3e11b83b10b02b12b73b927d2e61f81a3371372374b87dc6b041f803fb6d4127d2eb0076434043b6e160127c27f0076326049ac9b4f2712b72ba2b81f40da6438046ccf8818c8f02a419003653a53673b93343a63683a73ba0a91cac07fc9dcda85a0ce4dacdb41cc1e08a88988f81d09e48a49889ec69c8c08d02232308b8a3e13ae24ea08ec9a4ea89ac9809a08e09fc9a89b09b45b003642f93a43b83a53a63b92f32a923536a36c18aa07a08d3e58c86412353a823623e00d88e88d90ed8cc4e8cd94e90edc59259504241e965419046d0021d8d410a32702b912132f271364162365367238321410b04010c40c13a227022207007123e2be12027223a087310806e9fa5ac12721772ba0ff2262ae23d26523f2610c7d69cf246c122922727e22c22a00ce4de4ceceb4de8cf0deceb879c1f4cf8cfcd84ed419c5f08bc1a05809c49849c88f89d0033837833a37933b37a362068601f0cf41a81ac9b08e08c820c4e8188ac8ae403ab32633a3793ac2fc2ad2b32a500cd8cdcdd8ce0ea8c94ddcce4de2597712c140da5c00fedc5041e0998ce4cec7e8798188ab8037259811b20621271ee1281f2fec654905f17c1fcb87ec6b0403fae1010fe8738061fb65a8187eda6a07fb655241a65dc4b0542e7132177105e86803b69ce01a75dc4b04037c36936a16c1f50f032e17106812ca7d953a045d01a8032632736632837a2f536732936837b
  | 4 => 0x53d571924b30fdc728053a00321c8814b34b5011f13b92ed3bc65884e6c8db96a052bc32194a01011dd2dd1e53ad1e93b00321d48146e47b4a24ee1ff90c8641ba9fe4b076e7f92c1dcfba8a071f6e5a811c04b043f4b1965e43b06e1f90ec1dc7e96b0773fae2810fdc75804046a4aa46c4be46d4bf4b60075212051b8510361c86014d1d05feea790ec147f4a1012992e92ecfff90c842412f72f90ec1edcb40906a52d02c1321b40b05886502c186cb32a0436188601010f51f50fd2c51812c82f82c82cc7b82dd1889811a45c4484dc480b60763108041f82d02dcfa028c2821b2d0e81863cb1b050cac42c12404383ed43947843a4ac42747943b47a4ad46c0af43d43e4602b9865943b046807a4acc2e02b47a079d0c918c5acdad0c4372196010af0780b13e207c42e07a43a4a5326410a058ca442c1864cb1b04025041c1fdcb10906a52c42c1010bcf910c11bd0c528cff91c10c82bd1f0b84a983fb61e012f043313500dba80043fb6e2010d87538043fb6a20178df0ab8c2a61ba08cf81b01f131bc010a50ad1f51a90b11ad1f86e7b6ea52411b933a42d42f1371ba0095413046846ec9f36e7b12c113f1a400a9730049f4cef2e9d52411f8ec9654904369d4e01dbfec9a0769fb1ac10ef00ffced10811c90fd0851ccfb91811847a002a594c15c6faa594864113c27298752190459402e1d8c13b956596906c100b96320432e58e01fea654907b7290641dcbea9b076dfa9ac10dcb6380436dd4a01b65ca4b06dd7292c173b652a04372dce0100fb4e89180fbd184ef10b90bce1ac43a2af0703f43402a550410dba9880499e1eea5681edba54907aa5952411a813117f1f70fea988041846854ca906c122fedba41907fa904241865ba4b06e57a92c13377403e13764213e34353b04223e442343637087b963a05f42d0f10635cf94f9cfa01e8bd3b72e524144dacfc85c432e54e013a0603d8fa83c83f721e01feb95490573310d86438043618ca01986540904021950c100b86450488402e150412baedcb5490618a506c10dc862805186cb53a07f72d0241532b40b0403af3643ef3b14233f03b23f140ff063b43bb0e30c8986541904932300eb4d88fb4ebd084fb8ec0fbcea94b41b06ea5042413f8009876504ebc2fbb72d06411f2feb9419041d8c8201d8eb96a06618c86412fa0dc8638061972d2c100fd8f8ce94f904ccea4ed45b4d9003a13e13a33f53703e23a43e33f60e52033a63a80af0b40b51f82fd18ad44c0be4d983a04dbaea5064116b3b336200dfce80efce84fccdb8f80e88f84fd01b038c600b876504e8cdcc2b02c403fb2dc11f4edfdb8a04ac04acbd06a09e84e06a44de196e52c113a1b91f53f71aa1f72712752e11a92e92fd1ad3683af3672fe2b22fc00de8fb4ee8da4eecef021f6163
  | 5 => 0x4894c289b405634f85645a35655b75325a45665a55b81e34bf3ba6cef95a15a55ad0944e0fbcfb94a16f4f8035d90e014b400d8732050c8f943fb5ce014bb725064100dca950552650c86538044cd4e4ec87f83854d13a40372e541470176eba5ac1edba919052a9952a46c1014e16ad6b149d5e54ed5e96b45b8ce91a94b10c51b94b8ec11f5ce950a81ecba919072e9506410730dba53807fb2a464100a6530041d3298c8641014c16915c54cd5c9694ef10854914d8025904c1cb9421907b6e5064173a942a04036ea5413a3014a92fd5f95ad4b55dcead3bcfb11f0eb8ec4eb4ec8fad1acfb91b4fd805294be52a57c56952b57d4f856a56b57e1a94bf3ce803ec3f06814bd4c4fac4fce943f94f43c899101a33ad1622710f347bdcea98a049cba90c864126d272432a10b061ed90e812e4dc6ea4b076dba92c12f9edba10904fed0cae86c1104955b4e992e53e41952b41906d7ec96a05eec9fa4b04053e520560334568293944bb72fa92c10792accb9ea4b0404fb4b04fc4fd56f4ea53c4fe57017b4b12ab3720ed0ee0601725203bd0f052f0e442f0d7632804df83cc390fd172ab46c449c802a1ccc10b228cbc5d01d423ac232488bc8b4053aba7c43b049dc36e9ca010db652805ca94c68100dba6406e9710ec12780dba52804ca404f04f25644bf5314f35651705264eb34990d9d3d53902a099994a502c10e426b0e84304c36ea16010d8520805085a632a04608dfc8945222220012e89d4724b28c3404ea4ec53e52b4ed53f16a87a632a042f044e44ee4bd36b37c22223f1ff787f53ffae7f12c1534d7eb96a0498ca2c053a4b55274e953b16627033d0b9ba6c43b07b2ea52412382624bf4b80b90fecb88053f48e42f3fb2a52414fa0dba6580699710ec1d7eca6a043fb5d60100d8752048e54a53ccbacbcc8f59012f11c52f54bd3f12f94c12ad3f52fd3f94c44f003b72d4126b4b64373320ad0ae1324e00b40fd37d0af4ef0a41ea00cb9640519831d8ca0133d00da980042890a83fb6620107b061ed96549051b938580a10fa4e61501ea06207200eba450772ff92c1dc9fe4b053fcc47a1a14e94fd012d12853cc4c94a82961ee58a811939d3f4212c0f8068014911fd497fae502414e74e687b932a07ae7d0ec1012b94812bd484b891a363ae9a81126a65b43b0403ae5141eb432190404a74a94fb4764e84aa4ac1bb1be0614e14bf4f34bd2b52bdb65e43b0763b2da81dcfeb6a0403fb2d414ed0fec8780719790ec100ec86504047f4bf4a14f346e4e04a2edc87690454a34114aa4b723a5ac11b4
  | 6 => 0x54e76eba52c15ab078017958e189579d8e56d18997a189d8e89943fb6ea011fa47043b1b706f06243f5e95ea5ec5b90076432041882886dd8c16a11802fd5cc18c6e81d76dba52c1065da6e94b041d981754f5101e41ed5b425ed0d8e18c85d98c05dd6f85b16f405e05e26345af6215e36226355a443a56c36f2635e55b526643c5b81ab0785bc5bd62f63147aea442412f3016f97f97818c96b57fd7858818cd8dd8e58e81c178d7917993c82e95b941178822c4dc1e04a95a97a96d805bd5fd5bf5e087cb43a0459d6d17845c85c57a18e405bb5fb5bd62f5fc5be5fd63062863706d57f6245e062a4600cba858053b98ad89a14aa46c13cd06dba6e94b0436994a012eb5e3eb6f94b0468437214a01190cae46c1652b91b06172d0e81d8eb65a053d005f05b26245f15f262506afeb9109056d56de1b2e52812291f4016b57b58857b96c17bd8883b6a1ee9ac15fa0616256274e00653e21350b8dcbe94b044844bc1843dd8a07bc4a04917d55c805aa5ea5fe5795eb5ad5ec5ff22aedcba990419c5f00372e981624694f97c55f13cd3e464a10e83bf15884ee437290e012fdcbae94b04393b2be52c10e70e80e93215f15f33bb0b11214f3016917e15cd79569d7997e4890188f4eb47e5224ee06f4ef5f15f547d5f30e24f10720e80e60e70168d7d978d6957dd5c97916997957e088c9953d46e50bcff418418ce5a85a95ab4684270c76438041851cd3b418d7bd08c2d4361d0e0147a428e963219050a04d138538d1b216990e8146e1fa52c1194a96b433f64e35984b247b4ef06985ba63a042ec1b41ac2fc057c5bc57e56b57f1a24ae5a100ba767052c6992e46c14ae5005795b957b5ed57c00c8732055bd2a95f43f71ce0112c5a35ee23d4bc3ef015d95dd6d95e17a95956dd5e56e07d96a89f4c9035d94e0116816b40fc15e95c4fbcfc8fc594454e754fe4fa962360f956c5215a4792a772fa5ac13832d94e01654b91b0405715725e45b15735e55605b25745b35e653687a653a053988e9690698fad5d7a50c864153300a654306996e52c13ea965e94b06d97a52c13d3803bc39c386e97a52c15cdf402ea44c15e0511f61f2e9a81edcb919046ad4a83916c805ba5bb4fc138015996e54d16995a169d6e8794ef15e49b14e84e84ec4f8c56137808ee92dcdc8dd05f405a55a6
  | 7 => 0x5f4e13bc3bd37e009640304ef93e91a8321cca0153c5bd5ef2a53ff5775630fdcb88054fc6c15847b87d01836dfa5ac1348e849f6eb90ec14ec4ea52c0ba6518051e16bd3d8214c4201651940b059ccc6a50281087510805581d6e8c681217640a059c4372dd6010db721806df24ca81018d58d98ddaa59d98e1d485c53acea12d8eb505674f863a3ac3e756b1683af154885a86099ac753a459b435945406346a8675676704f513ba3d2811b19b05915ba5c93b0534806325e76336726346a66216736356746a72b2684e89cc54f43f15f76374eb227589126308b5998f90dacb37a34ea85e93a12b96b08acd84f1e01bc1be5be409d15994c84f0ee05b836e9d60116975a632a0421d4860166513846747b13f66713e40e3c062e66e6a25fd66f6706a3526b87d43b04be7b50c864100edc4504062a62c67e5f966b66c498c538fb6e552410fd3e363c018a16f59a18a99f17dd9a58ad9f506754a95e01303e75ed4ea27f62d4e14ad307c8dc1290a0fcedb940904888880ee4dfd94e502c133f33587dba5a061f6e9a8116c4ba1b21a657e1b03e8dc9e43b056bc9954dc4b44c84fc4b84c04ed1bc8694c28163a0dba21806eb24ca81018fd9cd7b99d09fdc1651f43e942200dcb820508cea005fd63d5ff6715ec63e63f67227d143dcd8d2da597a92c13f2db9ea4b0761fa5ac14f31ef3bd424017e56b99b18e57ed9b57a18e98ed9b89e51c02dc7b0290c209c17fd8847b99996bcd8c3cd7ccd900290c8c11e24ba1e14a55f347c47456a2310f43b787c943a043c08c43d47888ed7bffa8c864186c943a056b48f11e89c1987ae7e92c11f812063eb65ea3b045c005f25a75f46665e16335f56672724690b01e507d149a57dc79d8fcce96a12e86f11b92d06ed1fd3b0032a590162000cba9104e806d17ac7a51d04e14904dcbfd5885e96a11d45c86ec8d18804fcc905a84f05f06b05a45f58f18998b18e859f73ee9a81017b98b99896f58bd8c198c9b91a11942b01e4a18346a1e353963b0660a00b54e74eb2599cffe16e90e8153f53047452e475017b18b19816ed8b57bd8b89b11dd6c518c2a81dc8113f94f87854dd8e4506400cba95051c93913a02f11ce16e50e8152b52d017a58f18f56e17b18f89a58fd18054fb1beedba769042bc32e9ce0166052c662
  | 8 => 0x56dc85bb56f5bc57206a56e16c579665602efb72442410da7438057fcde17f69d2e46c1edcb909045d16e432d90e01641b90b0406e46e57377246e67256e70ec2fa282cdbe1ba51d13a8fcc91ef0b45725ee0e0a5b943a040294c8810dba32806eb250e810d4b12f47b468b2594c64163901af9cc5bf9cc9ab5bfdccc3989e9580bd15d04d96dd8e16f81f7f72506410bb0780a901af1af9bf5afdbf8390c5ee5752d7c8af52c0ae8eacaf006bb6bc72e6fb6bd72f6aa6fc6be6fd7300e373147a0630b86ef5ed6e046b4e106253c5ef665199a01949b419b72ffa6c12760fdca8805497b729da410650ca732804701ad9addca5bd9a95ae458cbb1ba91d41d17a119996e50e81da7e96b061f2d96810da7328056f29ee50e8153f0a101ac5c8db901b0184255c99bd8aa54e806af6646b06ef72367e6f06f17240b757121b8c1ac180ad4aa14c17514ad12e83f7a96531904fdc1b8ae86a0fd14c96b929019969d8a16af727a92c10e4067b6c943a041bc372dca01a96310905cad8c68101aa18f5aa5ba1bf19ddba5aadba9bf42c14d14cde6bc064655a8ab96e80261d8c16ad6af0ff414a14c4c0e0009763705790a917d92fc857f6205b00665a35347c2f53a01bd5d94f425ab06e36906364185e06001a95b95be59d1b99b9dbe82b5aed6fca8caadaadab5c57e5ffedcb7690438859818c36dd0e0175b732910b055d3f7244241b74c91b04067f6a06bf6f366e6e06e16f4965ec4b0428dac8edc5e08c14d0f988e95dd3e90b83d94a15ed2dc2d7a59486415345a2019f18c5af19f9bc19adaf59fdaf9bc429002ea5981161a6b943a054f032e50e014fa22bdbaec9b056a90a02a7fa5952410f8e965319048889d02bd3e95bd7c035630ee555cc79372bfa6c10ac53e612e851006770cba72805ca98c68137ae963109042e1453d019c18959c5b918fdac5b9401cc84416a32d4c5e4723344f010ccc2475352ec8ac3221128135019b9b898f5abdac1b8d3c94fd9d19d8edc3bd3a84d045ac14066d66e6ad6e163c6ae6af6e20753303b84ef2296a1249cd9cd9d4ed548c7fe1dae52c14e85e613230393b6ea42412640695a955906a42c14f453b5ba0db7328055cdd6e50e8146df250e814bb725024167e01995999a9599dae58d1a999a1a9dae81b58a41a59e49ad4a19a99ad3f943ad3b8139260
  | 9 => 0x17687a73e516d1a216256276a76c5fe4eb4f54b92a247472a651a04cfc4a0563d6be2a25c8bac953a06e97106c10a232a510a0407607627a17a216833e52e117e4d80073f77f7617b372e7a07627a13bf16712e0740757dd91d957e168deb0ccc8cd6a0cd8513c46e1f30a443b00a6532049a48ad5f55f0880c53d6b833e562fec4109056ab69bb12c101ceddedcf5ebdca9df1cf9df458c2b1b12a66d7617627a80f957f5611746e762868a5b776a3340e414ce59c1ad4e0c95726244645a0221edba6490419169c07ad53676c57ea7c953a0407377777ab72677873a7797ac13f1b0637edca919047e5e8c3b0cbc2fccf19a1cf1cf85bd5a7b725964162e0f40e10bf0f51fb0ed43e6731e80ec34e0ab00ba722049531ec9410905a6a11721407327a57727347a672177377413a4fb4e833536b4f2a965409058c5df95e8cddcddce17a9bbd3a0dad5eea590424112833a57c33d0e818cecdb5498d81aa836d94e01edc9549048b2df254e8172b641a04288072c77e76b77f76c76d3664f44e1965a54b04cc5ba13ebb7295241b7ca53a041f9cae9068172b951a04032e90c1951a40b07b729024101c89d89bc5d8dd90cb85e8ced5f807217747237757627247637770f0598cdc99db98d433c7a04e949c2fc6f94d02bc6e832e94e011e6338254fd5a95b006ff77273f7217736ee76072276177437f1273350fc0ee50d558c5c91c95c9d6e1db03e1cca015625240bc2f200edb9505aa4bd0cfd71b74ad1b114fe46a81aa1ffa5a815c6a81ac6ad952e42c106b5645652265d59d5a13e04effa50424101be5ce5beddb5ba1ce9bf1cec48428ceeba59502416bd0f553c4fe0b67656a262a6fd6fe5625616a46a5564e96410904ce5e1ab7c32994e017c18019888558d3cf29b652c1ed941090406f36a86f47336f57676e27346f63730fb256d485b66f85ac2e75777605a55e12ea0879ccd5294bf006f27326f47666e17336f573467c16a07a2f86246f767f1ac06f1aa0cb7538058d9d4ae46c112a0c1e8ec5756560464329d4a0101bb9cb9d89bc5cc05ed8805f1b17d2ed563a75b94b0406ec6a16ed73f72c6ee7606bb72d6ef72e76136c0f4720edb876905c0a75ad5fd5ae6f06f16f343e56c2bf3210a00735b01fe4622e247b
  | 10 => 0x44fc4f49b95ac18207332605b80a65ad5eb6a45f37f80c6ec2f99d5d6e90e8163d16f3b56ab11b8036e26bb01e95f95fe5dd1f99ea1f9dfe86b487fe1a21137b03ab7ab7ad26d23772173b33d6e323a1e05bc5ff7f316506081ae98844f47f772ba52c16a4b7ca43a04ecc3e4abc7881e04e97b17a5ab5dfc07f67717e34ab6f27ef6ac01e85cd9e89f85e8dfd5dc1f89e91f8dfd86a447304e028e9dacde9dea4567a1ba2336fd7657372361bc1365fb1a81612676725fd5646bf1372687781387fa6e672d23a18280ed19f86d4262825fb8723e5f601e81cd5e85f81fd1dbdf85f89fd46a034a772f3a66637a67a811fb5188025d4d412316fb66f6642346ea6710fe13f6f90b60fd12001df9ef9db5efdf80ff8b90dcd0d06855d59dd5c8077d73277e7bd7f176c7be7a07bf1a563f0b207d2ce8dabd981e8d885fa98bd9ad2f071061b65f96766f76671f567737626413c62923a6e266e5f200ba732049b8ebc3817b2dd7252c15ec0c49c4ec494077a77b7ed7ba77c7ee7697bb7bc1a256337d3b353a4b95ef4e337e3a07383b43a13a33a43a50793a767a0db753804ea4ea8eaceb007787eb7b87677b97ba37656e1215f456137f7363a301dddfa9de5fadd99ee1de9ee4fdc5fceb45d02b5aa5df1df58c13f4dad299a36e26436f62366826910dd55e6597192c15f53765ebfec641905790dd97b4dd0dc807747b47e87b57777b67e917c6ee6a67682366aa76a5b25ec23e01dcdecddd5f9dd89ed1ed45ec5882a01cdde96dc4c55e5f81bfc1c81897bc6356fe54c842415bc4ac2959c36f06ec5a506512d23f416c02c8ca95068101ec5ec8499952a42c107847823501db9dc1f89ebdec05d81b828ddd589deecda0988223522b01db5eb5f85eb9ebdf885d45a95bd0b48843d1dcddd1dd5b9d000a643004d988e59ec8b88e02b42b0ca95028132a410a05952442c1ba4c91b041fc07677ba7697bb7367a876a7a93e716f244d81f01f419d9e5db1db9881de96aded0cec4fd6c0cf8d37d1644764ed288d0327267da7b953a054e8d902d4d98d9d0d407657a57677347a6
  | 11 => 0x407e606099fa0183a7b50609dfa41828060ec7b81a4180a25be1fadfb1fb9eec1a878c18336fa7627aa432941b04182e2790a827673017a00a543004ac5cf9be81d90c2016f20706212ee6275e9060d18bc3e8029c854162107b4a207900431010448529ae8f246c100a73110407be7fe7e0060c9eb5ffdf841820060cd0f879818583427680e06f07e37e47e61bb38182b67076b27073a7a20609c9c8ed52e83a49bc9cc8d07f9512b26b76c3bd0f926c5a276a2780f822b26d22c62c77a62212d62a627583e988d8ac07bd7fd7bf060c5ff9f81ffc183243d1e50605cc0f26e7179060b198827e21ba349bdce41826060b8182972e2262713b42727286f17e91fd73726a5a12270f412b76946c22b01ef1ef5ff1ef818307ab7fd7bf7fe060c50f0791f58b7f00f16e6060ad98d985bb9f85f89f906e4c26e738060946e0182d060a1db1fa4ecc9c5c9d7885e9312967d6b573662876887dca5a0448c4a84edbca94b246c146900a53200470f96edbac643a072eba5ac16ed2e62f52e22e40da53280588d94f246c1daec65a0418007b306099fcded418277a27f47b67f5060a16342d4881ee5eecfa4995dddd8df809ac9a08a55c4a6f82602c5c43b84857e1cfc9898803b57e43bc07b27b306095fc9ed018267a17f37b57f40609d0c86e95312e4b6e46757b77b87b97ba58fa06bc036ea0817fe6e5009754704989dd1fe4e9c89a5d0c86412641641b60fc23c22e5720fed858043983a4d895c8037214817392670e71fa26575cb43a047ec371d4a0167b6626b06e56e60e723217b7b80e4dcae96b059f19903e69f2d0e8101ea1ff1fa5eadfa9ff46c0b09ae9eb9ec0c1a57246f96f35eb6be17801e9dea1f9dea5feddd9fa1fa5ff06bca1ceb59a9eb5ebcb23972376b73d7f023c1e26f213c6211ae26d1676a072162356a6e5
  | _ => 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem checked0 : empty (outer (pins false false) blocks0 12 500 12 0 start).last = true :=
  by decide +kernel


def blocks1 : Nat → Nat
  | 0 => 0x46bc6c46c86cc6d05cc4ede07f16b060743889062654963b041c81a018c30a10ba6328041b45ac1b001ac1ad1281ae1af1b016f1b117000ba966042f84dc1ec6706ddd12b241841bc4d06a01901c01fc3ae9d20107007c0ed87280429c1c42ac1c81cc2b41d01d4d0763c2bdd298ca810af0069c6a048c6a46a86ac5a86b05ac1de595082411625971b213b0b900b87630449596fadfe5ac17eea4c86416c4885fdf0e90b00740720eb75480420640b013b0ac13f0068468868c6906946985943ae9960117e06113b0780754208045e5aebafc9b045b0021d51010760770781a90fcfc932190421d0820107787dca6a041e448c1941eadf719681a32c91b043b6dd20174ba32a05d2e98a810a70781a0546210a0401731740ef175176177136178137546432a041884baa5950a41c965429045f028c49049402a1d8c10ef0065437061eea5a8144372e12010dcba88072ea4c641cba921906e9f25ac1965321904032ea4c1162876a93b061daa4ac10e30aa06d076210804480210842010fb008432404f102a4387ba65a04d54013f16016210306d148187004f84fc58058458cf0e7b87c96b050cbaf96b07b7f2e2810ed874805887dc96a05bfedc93907fb7246416d95324ec1761f7196816c21d4ca01004d44dc4e03dd51d8ca810054324044f7298c8641754a93b0612e98e810eba758044a8012c12d12e1300ef131cba87290402ea108100fedc5042c821d502010d87548043a1d5201654910b059524c2c100d8763061fb25a81fec910907fb24c241ed7f96b0698b246c10ed75480612e98a8175dc63a049632c91b061298ca81001cc3e83ec3f02ec3f42f324c8424112207ba64c93b0448c02590dc10b37403298d41ba6c93b0728c842410eba648061ee8ca81ebaf93b0400ee0690b00ef06a0f00f10f20b10f30b2edcb87907fb72e641fedcba907fb72c641fedcb0907fb72ce41068987b96b04032ea0010cb9638061f2e5a810cb983805d0a800dca84041901942e819aa532cec106987a942a042e82ed9532cec106806a069541d32a4c8641932cb1b06a4b2c6c10b80750dca658045077078079b932109061e98ca81a6cb93a0400b84c2e41ea1e950a81a54c93b041bc0372948154cb93a0403699401fb9321907b73ee6c1edfb96a0553724e8100ed654043b550a010060af06e0b05d887a932a06a4f2c6c1a93cb0b0566586800a7000001f041a029c00001bc10a90680aa069edcfbab07fb729a41fedca99041a418ea1ee5ac1dceba8a043721ca010dc8748041da1e50ca81fba943905972a52810ca9428061d6a52c1073074edcf96b0437194a0100dc654049654932b061d64cac1065075421807eea4c241210864c2c1652931b041d484201010070072441cc024c85410093213053fba931907eea4864154ca93a041961d2a4ac10dc54280432e996019654219041d0842019632109041b83298ca01ba6f93b040060000003f0418018818c000033c106300000ef04372a6201dcecbaa0432ea620100b876507fb72924100edcb70403aea541feba93907faea5241fedba99043290ca010ca93180432a4ca0100a9430061daa52c1feb931907fae50e41076432806192e4ec1243721d601875b94b041d50ca01f96543905952a4ec1ebaf96b0436e9960100000003c1000005f04000023c1000009f0400002fc100000df07b73e62c1edcfb8b07fb721a4100f983506e1fe5ac1f93210907e5950a4100965450432190a01054210807e5908641
  | 1 => 0x13333343352f43362f500ba8770478c68898c1a0cf5c1e61a623e1721ebba9c91b04e1eb2ae32c32a17300f963507e590c641f964309045d818e1698ca8105431080616e9d28113cf963109044f549d8c68108521080485d0c2813300ba7218069f24ca8100c88c8cc90c98c9cb987d85e46d5922038598b808a4890aaccc403190d41742a91b061f7192810ed74280421d0ca0174dc63a0402fb0eb2fc2772fd2ff2be3202bf501b41b9f22e4c6b49ed60a54328040150c8810edba88046b85bb2e995241ba7dc6b041ac5e402594d41447a7258c86414ae97712c10eba518043ae94a0100a65120402994881965c31b07259482410ac087520806e9b70ec175a632a0402e90b92ab2ea2652eb2ec2ed2ac2ee2ad0e513b1fc06f0e72f612617f00c965305a6e597292c173b71952412e01312af965c43b05bb87dc6b04aa7fb710e410a717716687eba6a05387db96a061f6e9a81876dc4b061d7712c1edbfc9b076ebf26c12b20e875280403a1d5010fe8758043b6e1601442dd3c96521907b70c82410e85218041d42b82ec6fcb9110e864280616d90a81e8fdb6a06d9370ec100ac08ac2809c8ac8ad09ccad49d3f2595241c965439043ac2a83aea620113f3cae8a9c1d94ca010ac965c93b04b17f07127e2332a10e307c3fb7eea281edfc98a0401d94881c986439065970cac10aec96421904ad3f0c842411aeba9fc3b05d6a4ca8100a847f0a949959650ca812240098765043de19650ec1d8eba6a0436194a01009ec9f07dc9f89fc8f8a808fc4fc1dc3b46b84b44c4372e5a0106d00dcb82040372e1010780b4649c83a03a401d50901225a9654390595250ec1136129ca65439044bc02ea4cc166ea724ec11290adcba9309047c04e99524c6c11360f70754108043b61c6010e687a941a046bb2e5042411fc1fe1fd87b652a072d950e41edfcb6a043b594a0165db94a0597725281fedb9390650b0c6c10edba7807fb70c641ba9dc3b0402601bb2222612632642232652241241e1d6e92c11e700cba430489c88f2a59524100ca943043c019decba94390448c4846fc2cc023a1fc23b23d23e23f232143bbea595241edfa98a07b73ea6c106f0ff008d88dc8e48e87e48ec3c52443e898c6d55141802e990a010a1964210904215086010000000bc12322332350680690d8752804598025d94010f50dcb858065d484241068fcba9090436148601321a90b0616e8ca8185a932a072ebe4ec12320089889c8a47a47a88d6a1ee9ac10fdfecba99043a068c2d802a1d94100ba8520402e9d941381ac1b4b6439c03b6e101fcba94905afcba919047b07c41b0036e99011f30db642806192a4ec1fcb64390436190a01d8ecb6a0401f71f81bb07e0bf0e0fedc949044861db252c11eb007d07d47dc01d50cc12221720b7242ec1e82f02f4032a4cc1876c93b0698f246c10e2427631a043729d6010ba7428069d324ec1000361d5010ed87580436150a010ae854a93b07f2ea4e410079479c7a07a46a07a86a590054320041807c40190c88100643200402590d4100964330402a58c4100a9635045f3e58c864100a943504c0701eb645902a5d6e98e8100eb754043ad50a0154ba63a042150ca0105432080616e99281632910b0590aa46c1cba91090401b41b61751ab1ad0720875428040
  | 2 => 0x4da0fb8fbcfc0ebcfc4ec0f99e1cdb001950d4113e3e60a334ba4acca94abcdd0bb4dd4a842a4ad4a80adcbbcb88ae0b909bc8f0bc4ddce9cbc822aa2782f32ee2ad2f000facfb0fb8fd4c87242c10b2edcf93b042a5d770ca8100f98d84f9cd88fa0fa4fa8ea4facea819183663f31c86c927c16d1fe2ad23e87a432a04da4bc542a944198032ea44136c3253be10a941981cce83fb724a412ac00ca92304bc0decca8dfce8003e133c3e233d3e33e53a43e63a53bb4cd84ef403fb6dc1edcfebb04f16d23d0fdba88049d0597aea4c641eba930904032e4cc136736817b00dba9306ea710ec12a2367178feda939043d8da05d6997712c136917200eda6404d9c5bc03b53773b63313b83b93ba37937c22b2692792eb265965a64b044fc69c4f402990dc13ad17400ec8dd0ecccb8ed4ed8dd4edcdd84943b043323ac37b0feba8804ce4ddbaea50e4117426400ebccacec8eccdc8ed0dcc884b8839c188cbc9944d889513a93048403f2e5410818ccd933ce90500eb45f4ca4ebcec0ec4dc0ec8dc47947905f87a83fc88cb32d3ba124edfdb8a049c84944843c4036ea001cb87649043d049448036ea160100eda8404df85fbb6bf26c13216990a811223b51232b01240da93280403a43a53203a73a83673a93682682ba1fa00db873048d4c8cec0417623c37632b1a23791721741bb20ec86909a4dc49a036e9d6013b275a642a0402fb3641a21662663241f800dfce80bece84e88e8cd88e9001950cc10f137912aba65439049887cceab2e990e412603252621621b41f432487a642a04b9a1ed50a811fc642930b072e950e411282efcb932190452a5b54c93b04afbb7f2d6812ea2e854dc63a048f89ec03733742ef37537733637823c1f80e62f3badc96a07b7f25a8107a00dba52042d0afd536e4e812e32e400db84f8dbcba8dc8cc4dcccc8780a8429872ee1ab2241e40e32292ed08da0da462f723a00db4db8dc4cc070b0875a64b0403b721410a900dc872042985d0036936a36d36e0bc23423123200da04e0da4b90dacdb0caccb3fb61da410a71b927a07f1f92e700edc87041b068c6dc7f06f03b21d6012291fe22d0ba232220cba6539044dc8b45bffb72424122d06f2e217216227116f3394c2e9d4a0100875240421d486010087522048c69d724ec11a80650dca72806e97252c120b94ce761fe5ac106b0fd8528041b2177192819652109058643c91b045386631c90b04033933a362289215430a04b087210804c72a631a0403313322ad
  | 3 => 0x43f72e201a9321090659728ec1db7ea6b041c035d886010760db721804b00d875204361c86010fed758061f24ca8187b932a075fb25a81cb9ea3b07b27e8ec10fecb880404a64221e6db9ea3b04db5d6e4ca81dc9fa3b04372dd601b7c932a0404a04624a14a34a44a50bb08cd09a09909a9194da11a46e8047f26f4a03fb4a14a24a34624a4463103c42e81dc4e4cc4ffd2b0384ba4dbc69c4d4cd52b87d04d8ce951ab3fe3633382a936743d2720a6432804ba8d9c4f05d8eb02d8bdc1a821d0860106717217f426011f0fdc9b11f4fe11f91fd2810fd2851810e143740770ee0b707406432e3fc4a92b9582f43b003fb6d414751b41ed965c94b046d101f61ef0f40bd4c6d518c6986d95586dc4b86e171e366ea7712c11bb1e1278642a50ca0146e87eda6a07fb650e41c964319042fc5b3258c4241188cff70c86412301a61ee876942b04ecc01d9480113f13072a651a04510046f43222fa64dc3b048e83a43d0ca86905a44f05a04f44b43b69ca01a75d94b04046b3e623b46c3e746d46e46f42e47042f00321050468c6f06f4692ea5952413610bb0a42fb3e9476fec6549051885c10c61f6a5a810a80b7b87ec6b06e9fb1ac11ba0f90bf0a800feb84046e86806b0db868a1da4cac1965dc4b046921fb65a81437c964309044b41d9486011200096525046e7258842411a81ba0076212047f3b67f0ec11381baa7d932a04a010e48a50e8ed50ed0f10f4ff10f8ff4bf4fd42ac1d112eb3b946627607a07b3212a31ae2ef1e122c1e23222640f73231652f22f400fdb84048dc3bc9904a84c0edc9890b84e4a9093662c1c08944643c90b044b037190a013bf008950d8ec50dcfe41c048890da6328050b84f06a43a03d45ac99c9a44c04c44c90fc1b449e9f70ca81edaf96b043b69d601010c10c50c8fd09bc9d0cdc1ad90b246c13b832d131331133132134010b90bcea90c8fc50ccfc82e58ca012e006826f12337542713543a0e12e91280f40fb2fa1023b612112612400fc09d83718ca010f30f60f5122003e44903b83a43b4042942a3a542b42c42d3ec42e3ed17cd96543907a5950e4142227a2ff00fedc3041e0184a88ae0e98baae1f65ac1b87e96b04eb41941981d373fae28132187dcb6a04ba82e8adc3f6e16012b71a8ba7e96b042dcc88032dd84174ba02f4ba4bac7f8aea1db24ac122eec7f96b046b018c3bc8dcdf0021d51812a312045d52e4ec1754c93b04bb03f6dd60100ec752048ac800ed756048b0215082011e436b22a0a32282fd0e100763200509cc42810ba7328069cf246c100fccfd4fd8ed4eb4b80ebcbe0ac2df718e812b084b732a0612e9ce81732a91b0403ec3ed
  | 4 => 0x405e25e353e0b5d87e96b0772ba5ac1209d832990a012764fc87cba6a04ba64b93b0405bc3ac5bd5385bf5e057f5e15a013d0af46300edcb5041c4cd13e83f72a20146c53aedcba99041dbb6e1da413f726f0da6528061e994a8122c4f32a40feda8807b72e4e41edcb94907b72e4641edcb9090772ffa6c133e07adcbe96b0769fa5ac10cb64280432d8ca010da7528042ed90ee46c10a5654b93b0568ca829d6e52c1631b90b0432e9ca01275066da6e93b041dc05a43745a55205a75a85675a956812565a2fd46c1a34684365245b1007542004cac3bd0e4f903b90f01ec988edc1f41f8ce42cc9c4b875b64b055f0917c3d0a5f06022706d00a6422061f6e96810dba7280436e90a0122772a431a06e9324ec172a541a05d32c015f55f95fd4f81b5e5743eb06017457643b065015e55e93d55f54f15f94f41b0c805e0e4f95a61b63ea42f3ba00a7541041c08f440723c1cc30a8edca939051a4f849b8a015d95e95ecff514c9b4aa1417054184057557657857957a539965431904a403ed0f1684ef830094313050dc43fa54d99047e3bf2a5792013b819560b96428056e9643190590ea46c168cec056e33e4ea5715725315735320612f500b65450401950941006542704b90f9d3ac6a0198ef0ea90869d7252c1153536dfa5ac1065b75c94b04199cad9068128056656756a56b52a64fb48a83250ca01572a65c94b051c02e994a012750dba52804835caa4c681e96310907b724c64122e46d012e958958d100dcba604b93b6ea4641edba939045e3b6ea4241754a91b0772bfa6c1fe96549076eba5ac13a23aa641a90b058c6a42c100541020520875108076dba4ec175a931a07fa4c4241014b8bf93c14bd2a94c54c94cd3c82bd3d4f88ea94ecae419819c1a0bc94a08d81a81ac1b01b53cca8c1b81bc1c08ea59690ec1071072edca439041dc998bbc1ee1dae92c12ed5214148cdb2a590c64150fc919c884187b7250e41073a96310904bec49ccb65c94b04af4a8036d94a011f40db752806dd7292c10dcb72805cad8c68172b651a076dba8ec1965a31b07fa8c4241012fd3fd48548880601f83ad2e152a52c70b06526b3804fc4772ec4be4fd4784fe4ff5205214e007d17a33306e2ed0fd87580661d90e412a53aa2e24caf859c021d940152606406d27236455663f2990e41a96430906a594864164372196014ed68c2eb71d432524864ca3b05ea96421904b9835d90a012602faedb643906d9328ec100dcb66075fb2da810b9ecbfa9b07193a8ec1d8fec6a0404ea4652ba4ac4eb4664ec4ed4ee4ef4ae06b0a127500a965307aa595241da9654904aae596a52c11b33621eedcea98a043faa62010fda988043f2a62010a41a32374bafea654907f6994e41fca65490498028a5968cac13fbb87da6b06e1f29ac1321a96210907fa8c8241fca321907e8c84241dcbea9b043fb6e201
  | 5 => 0x43c82c50cc1943a41b5e0f70e50f8383fb612010fed858040372108100dc85204521ac13544d541630674eb2ac4f212e5732a8064068601898ecab99a73b91b04b0da73280401d8c881019f59fda81a85a899858a55b58e41a1d0f553c06353d1c8076320804856b5a453a24a2ccfe93209043dc067a67b67c67d67e67f63e00c8763059dc7e96b04962456863462c0f0537794e2132d8e81632b91b0401d8c90156457d5330f875480698ae46c187fe96a0613698a811630ed019c19c57b19cd9d19d58d19fd6b590ae46c14eb67c12385cb64a0590a4c6c1643b2d9601492d80215090112d6354bc3662b112327127216700dc75404d91890391532d8e81019a19a57919a99ad9b18ad9b58b07a44ed29c36990a012ed5a40b943280590ac57a0ae0b60b50721e906a4f85e6008762504ccc2c81d9086010ad57f13c4f70cba8580401d90801876b93b057f4add3ec92bc0ad0b30a033c0b40b60b50a85f20da7428045c02dc2c448830ba13233a0bc0b632f3243230f752d63a87db65a042dc0663131335074310804fac2d69d2e4ec187cb65a0432e9d6014ab52c018f58f8311998cd19a0ad05018e18e56d18f17ed8f57f0bb893785b86650783b95b9e96521907a5950a4114cc59958b3a59086410702b0018d18d56c17dc49ca96a52e4ec15b35b40a02ea570018c96b98d57d449589456b6ea50e415b1274018c16ad0818c56b18cd7cd8d57d048c394637050ec96c11b41d98982190ca013a4622876b94b04b07c27156b58b94ec7b72192410c8652804062b5a63fb5a762e62f5ee6305ef1ac0fe0e03c0261d8c14bc5aa1e24676204e000a97650478cdf97f0a832e9d92413eeecba949072ea506413ae5aa1a0653941b049ec5c0bcc1c7b6ea5241da9ec4b04d90294b81ca94c68100a972204ccdca50c6810bffec431906e9710ec1017f4fb57f95e58818857818897845f83c12c02ccdd8e33d4af57d62a329336ec9654904dbc6a10f4cdc03b724c15f52f23381e61a8271166067dbaec9b04cec8f7f6e50e41dbfec9a057c7fb190e412b73f69fb1ac12e453306c00dcb95041b92ac1dcbfc698b91f328daeb96a041c3fb0c4241db9ec3b06e9bb0ec137f2610b12038c05f05f15f35f45b35f54b4a87c96b052dd7f10c039c206c3e2017b8ef97bd5a97c96c57cd6c83842a828c290d9d34a056e5fb593e90acdedca7690403ae58810b61e607d0ca75280403fae5415e44342e123a0ab23b5724b72ac0c8752804aa7b721da415252cad837214a0153ae990e41a75b93b06172992817fb7298e412b2
  | 6 => 0x126c16d1ec1e61e81b917456f75ba64a055b09fc7f15a8cac2d97c94b8fec0369d4810623f900db7560418036d50a01742910b05595a1e9632a91b04ca01fadcf246c10db73280406f86746fc6bb6fd6bc279439143a4d0720606787256aa479096b84e18917801d840c06fb6fc5a872472647301bddbe9bec19c6e1c8da882a9c9406f56b86b96230625a75ae37414853f17a1806f46f56706f86b76f96b82751e743506e0e57095a667472147543e6a51340064324056a56ec6d41c56b12e47ad8845d4dc836e9d20167a754a63b045e94ed784eda176e92816ff1af175cba421905d690ca8132a00a432005088eec7245c4b20c2806ec6ed6686ef6f06af6f16b026d1bf17c52b42c0bd06051357e66c2e046d2eb5b05b45a21e40bb4744bf2385a54b26e20a92374eb49aa0f9d9f568ff724c6415a7641de1ed90a815a83b8290acda45b0dbf2e98864116936900a6320045ac36e8ca0116c16b174964310905b80fb59b8eacfec69594a442c152a310a07b7244241ba3c91b0406e163d6e46a46a51b400dcba2046ac69c69469919cafd3fd4f15ed4d12b05c95f14c0c98e06c1785eb4e507f5670db7428046a033b60a32e5b74c93b048f406bd6a01b01af1aaba93109046b15e06eced86e86e05d406bb6bc63767e1ae3362ba63b1d5c4c3604b43fc1a101ae9aed8d9af5af99f5afd9f88ec6b4fcc2fcfe82ace63a3f543b4245703f70a93b52256b00e13fb33233f33501ae5ae98d5af1af59f1af99f48e86b03b868c290fe42a8d6396e60f06e843a0a33290a50a83b46af08fc82f8fd0fd8890380fe8cc43d0cd006b86b96bb57c2b75a04ab0be42600fec9507b2d90e4123001ad5ae003258d41b64c93b055dd08529806b26b36b46b56b66b72331a5ec9321907b724ca410b75781fb3e93ed3eb01abdac1ac9acdad00372e1814373eb5723e93e701ab5ab98a5ac59c1ac99c46803cc3d41f874ab62d6ba0aa17306b6a06a34b318d90d8c1d83b4032e99011762a6077dbafe9b05a95ae98cc1dc3f21d6010fe6b8c8fdb6a046e406a86a962466b17b5e50ee0f06280f50eb0660ec17307001a9daa188daa5aa9aad9a9ab19ac8a05e8fa03bcf9c1e14e589dad01950a036ea120100dba8204ba01b81d03c42b4cf19ed788d0f50f4
  | 7 => 0x5e95e99e9dd99ea0df5df90a87d1e807c87d41d2e9ba4ec1b54e93b05ba773fad68112b73a13801dfde81bede8de91af0de47b07c47dc594077e77f6fa7a07a17a27617a32ff73200a8755053c0dddde5bd16dcfed8bd5edbf5ca402a194c12ef0c8542804b988ec032195010661fc598cdbf18c1adc7b079c5807c807796f477a6f577b77c77d73c77e73d2fa26c5f75277732c1998ad3edbe5e98cc5c94ff13b0dcd7b173fd00da87104fd99c8b5fa522303fb69e012e206372948a8c75287285291e11e200da96407b6990e416f7463eda930905ac59064c2c11e072a641a058a07d18ac07717726ed7757347762646283b50b64ff6f177e6273e14c6f9d9546aed8eb96a0546195783f85d66da01dbdba9dc5dc9dcdcc9dd1cccbc09895adda5c4f13f23695e23ed6690fed87804c2b962f69da95c97b1be80258c8c16fa6fb5ef6ff2022796241b062348e01db1b9ddc1cbddc48fdbf55a0d993b888899ca5231d3c45855d53c3b2ea4e417371ae62100fecb50470fec87807b1950e4100ec8650407667676e276a729239dc8e96b05b944e9b99bd8ea407646bf76776876923731b98f9d39a61950e4126f11bd13e53a1bb7ad950e414e6dcfeb6a05cb407612333a44ee4e400b93130559fb72cc641864cb3b04073c73d7606ff76122f5387693e40f03a1a93b10b04281af12fd098c42810fdc878049943618ca01fdcb1090618f2c6c101ce1ce5ce88a0cbc8807ed7d9cc407347356b07367377386f77396f82b52270a807c0692505b06b40a63335ea17406279b81891bc0fac2c579d7e17f1ba42956c9cc17cdbc55917b92f17a57b17d09fd7c47b07fc7e57c97d589d885a6230db7548043818b2dd724ec10e162e0dcb74807fa4c864106e74b632a06d8b246c11fe84db62a04072c72d6a872e7306ef7316f02ad0a6541d018486ac5e272616c59ae1ba029cd882a57d01f57ad79a1294ca8184dba2a06e9724ec11aa0dba5480588589152884281065ba2c91b0407257266a17287296e872a6e92a61f873407906d6845b76a57324a10b94ac5bb6ff5765e95ed5bc1e75be1b27215e64ad36b2701f01a71a6a54b93b059bc029508813f11a61a71a801c893c9c8d9f9c91c95c99b95c9db98a8c7d5cc572c1d81a95f96d13d1a89cbd1f82d818c025d51415e55e95b81e34a94f45bd377
  | 8 => 0x439d4dd0b080cba748051edff5ec81820063630060e044280641b306b00c7644059d831d0ca0106c07f52907a00182b060b0bebfaea4641060cd9d018360cba64804182200182477f060a1fa16956987e569c077e7e67e77fb7a57ab7a76680018220608ddf8182506099f9418277e62f523b73f0ef78a26873626a2712747a2060bc9bc9c09c9fed9b1bc9226500ba913046f07d17c818302ec72d7f717c265842a91b044275081c852771b24f747b27a4fb4fa018c46ae98ee46c11bd4f41b02381b101ff5ffdf858f06bc6a19861f2d9281c87f96b0470fc84280471a401fe5fe9dd5fedff1ff5ef1ff9ef4de91f10bd6915b0fc8fcd69500e655acdaf4fd48c9cda1f2a5a816264083635e936a62f36c0d853280486b36316e906e6300dc8548040361d1016e40d8432804326626385cb63a045f807f276e7f47f57b52e56b66a47726a76a86ab4712bd2b76e50f801fc5fc9db5ed0b91dc57c06bd7908e407f076b5e07f176c7f27f37f47b37f53712e366e57e2f76b422227a5e27707fd77c23d5780dca85805ff9a94ce9a98294ad5d4a4c6c11a23684e92fd469feca93904d911cb5fb29a81fec943905fa4aa007ea7657eb7667ec7ed7ee7ad7ef2bd46d3e4199f1da9fdcbc4f9ee1d50e417e100c8752044e9da48c0fa46bdae9999ed10b1dd0f99fdc3f71d60117b1700c764280407e57605b57e67617e77e87e97a87ea7a92b87bf0770b206d2d59dd94fecefdf818e1afda8468d9ec28d9fcf88e5ff0676c1d4c82017650a07e106b3e20c85328041a5dfde81b680321d0810fdc748045a831d8ca0100c7654058b031d4c601eba91090614ea46c101eed6adef1cddef5ef9efddf9f81dfccf0ab888ded41b42a018dcecfc54b8ed5ed8032e98c14386b467467ecbae96b04c921d6a4ec16d9b4cc8a8c35d4ca016aeecaf96b04035d950115d85dc5da99d1dc99b42addb80361d0810fed74804cab5fb296811dbf82a82ac07b15a17b47b57747b67753325ee6210075422052e90b9aa818dea99896b9494361d0a0150be935223a923c48627a5e96681735e82319653109047d8eca5a047fec931905be1bdc294bfc2906ac07ab7277ad7ae7af76e7b076f32c42f0784fe3a57a63cd5a941e5e507372d72e722874a93b0401d0c9017667656f45e243000d8654059d8ec96a07ae4c86410f60a3671d8eba5a05e8836f373f7301b73fa5a81101d407a4
  | 9 => 0x13e814df02a4fa865710a75a94f127b4fbd7eba6a0432a33ef546519f40061d1991fc01877061e01837061e418383f53672a933e46e23f1610b05cc0628c183c7f406284aad3c97edca8981390efd2c44a92f1caeea7b0ec1339153ad390c8418667fb56a061a5990f94361d46013785eb3e60076512048e42896913d89d89fcfad1cb8643904f67800186f7ea63f061c81873060c81874060ccfc0d897c1fcd7ec3e0998187c4270d765280579cf840361c8810619dab8994b8c3fb5ca010618b2e9d52414e2d76ec4b04bb0f909b09a89ac0061a5f918e5f94186c061b4182c061b8182d3ea33c10ccd18c4d8c6fb5eb7e9061d802a50dc16ad5700f14e60fb6fe4a40094322057a1aa16f03c4ec8984ee938c183d5ea2642654be2605ec3e12e91b12eb0e12695a30018666367e2061a01869061a81829061ac182a3e73393ef060e49eccc08c44cc28896647e6061cddc8183c27d061d53903e5fb9bf08c99b12d98dcdb32ebfa6c166d5be42ed8feb6a0763f2da8122d1b953e4bb4be63c1af27e1b3d8fba6a059982f2ebfb26816665bcb64ec3b07fb0c864100183e62e060fdee8186106088cc5dc8a98198206e56677b5b32ab457b08b14480060f58b4183e7b906180186106080186206084cc0877112a0790657bd061a81b5de1cb5595ef9df0186c5b2412b818307e5060cd8b81d96d822782254c9f92849fc7c40060f18b0183d060fc18607ff06184182032f638129078064770061a5ef52e9cb15901b0186b5b13d2b4182f7e4060c98b4d896d50946090e52060a12810e87c01d81dc7940060eded8183f06181ffccb8c9418315bd061a06c489c1869076e986439071f6e9a81dcfe98a041c80060dc18387b3060edfe8183c32a0f31ff7b73217b81ad272300060d9ec418377b2060e01839060e9fe4183b7fa3b73294ed060b9ee01c9e5b87b60e97be060bd1c9ee944a7ba943190402ea4d416b24a452b00ba43104fc5f801828178edcb43905bc1f9038df8e18a4c6c15b60dc8628061972d2c100182e7a9060bdea81832060cdfc87a5ec8b060ec9f19bddac881ec08880060b57f5ea41830060c5fc018327f1320060803e81a4988bdc7e18adeb4183a0608d2aded4990183c6335fe33347d1f95a63f6060ec7d468c9a09c3236e9a81280060ad7ec182c7a7060b8182f7ee7ef2fe4286e70f80674c9cdaf58a5eaca6766fb53324183a5a07ac
  | 10 => 0x418f047b3ea56853b2a000a964604de0025909415aa2dcfd9bc02a58d81670061b11f98864c2c1061b50bc186743106e6f6433751930b075fae5a810d851080616988681ba6c32b07b0c842416362e9eb9fc3b054a00062dc1832062e418ba062ec187a062f10e0c7735e12cab9da418e46f7009762704187411d26242906a47b007521205c864c2c106947842b77876d42e5337b55eb7e20018b5061d88060a9fedef5f8406a2062d81875062dc18761da90025950c1062f99f8025d51c1530536974210905a8108848559049818a95ab9654309040062b4182867d062c41870062c818713a00628d4c1cfc18a02a65b52a867332f6222a962e060c5f5bf42036c2ac2b00018ac0609d9f01828062bc18b0061bc18b1061c10b4dfc5e42d01bc373e62e060b14a84fd6d018a27623f7621061fca94a98a9d9c8aa4aa18b4183062f78cb98c4ffdad4aaed9710ec12ae3a636a6af5bd5b50018aa062b418ae061b418af061b90acdf45dc3982c81b570daa018b71335286f46f577a1eb6eb1343f5062e59c0dc0dc4ac4dbcdd418327666b02af67b3fc3b076e3fe4730ba67d2206f633c6f81365a16e96b24773775a45a56a385b632a048bcde4eed14746a610efc0062a018230609018aa062ac18ac061ac18ad061b10a4decebdcec5d43902c01ad545ce9a981828062d56d1bc9bcdde18bcdb1db1cf9481ba418b74e567b7614d9b968149dd91ab87060c19e4fe8eb989cff0ffc41f85bf7b66f46ac34ee908bb2ea46416f56ac6af4721f53bd065c64e93b041888b000629c18aa061a4de1b91bc9ba5bd1bcc029951410dba64805fa43acff43b840018a206194186637500d764405dfdcf45203e1bb83cdbc1688006288186306190dcc6cd7fc7c0c95eb8c8d6ddbb5e81bbe90b246c15a0d7eca4a043c035d0ca010f40018a106180dbd4859e566a0061e846eafeca91905ba9ba035d8ca013f10af0b03370018797f4061ed9f8e80ea0eb0fc079c7a40061e1fcd9a018797f4061e8187c060ec187d060f0fe4dad7a89f57ac688dfdcac5942d1b6767f806295b8ce9d691cb93c1ae5090363e56f73467e06081095a819a4fa8df97c55c8fb17cd5cd78d3cd0ad3f4036e99810d667c6fa5d46580018767f16667f2061e01879061e81839061ecfdcda5bd03f8df458c1f99060f99a1fd818a3060897f5cb1adc18a54b312c72d63c32422a7fe56d3a5667
  | 11 => 0x40064e1ca018b4064e8193c063ec193d063f12e50ac2b59c4cf5aadacdd7ea062e19802815ecad1ab4d9cd84e91b981c1adcd8d6dc1c81c40064dc18b2727064e018b3064e4193a064ec18fa064f018fb4b842a0ac7fb37f661101c9fa419644ef4a34b1064c5e858fd9ddffdfc13c5ab0cf56d956632a143e7785bc4216d7b0ddd140ad58913e89a17e01e498c03b24d41dc9fe3b043dc707c24a2d090c001934062bc1935062c01936064dc1938063dc19394b54270a95b76a752e6e0640372e8c163d06e7e5062cc196043a5b87f77ec7fb3736f96735765dc992b49896c90acac4c864c2c12c18be4f55fb07429c80bbc18e0854b93b049896e4ee818b9360db9fe3b057d43cbf8c842410dba518041d77278cac175a621a06e9324ac13fa51a420a040064a4192d063b0192e07e062e59f0606099eec19367e275bd96a055a95ee5ea3aa0019286f806290192b064b018eb064b52a41f53a8ef8f98dc98e81825009430304b9018a73e65f4062dca8d9e94856c0dcdfaf6bb25a8116e21a540a051fc4ed9bac942a0400648dbcc187f0649819270639819280639d290fd81e018f95a60628c18f657a2f262b27fcba9409051f1a8d9dcdb994e502c14e36332ff5ee3e0fec430906eb10ca813224c8694c2810018fd061e418ff0648418e00648818e147e3f007256a4a071ab43fb6ea015c4061f019297b863c66f452f54fc9e13edb93090418f500632130579cd9818245af2a65bb419e55e40063e418fa063ec18fc063f418bc063f818bd47a3ec06e7bd7ac4a262357e6a9511cdeac4a5895f85ec818b73f1edc93090489d5dc1981826158bddc57856e56b4de418f25bd06b063cdf8dcc96f8620732225b991f018a487dba4a04192237cec6f93b049bac632a0490018f4061bc18f8063e418b84753a93aa6263fb2b13b35b95fb37d067063bdefdd9455ba2fe00fed86061fb196810fe8728040063d018f5065062b07b818fd3736bd375bac642a048690c2810dba2180406bc063c018f106163f4b0063e52bd2b52b96e40063adaec18ed063bc18ae063c0181df9df418f87a46242f063e4ac964c93b04bcd6ddfd3fb194e414aba7b932a04bcd2ac369c86014ab4ac0018e66b6063a818a9063acee5b5f06847786b85818f356b6b35d5b182a24391384ab099d84f555e25654a777f01ad418e9062a018ea69f894c841c85d502814a7061b18f5ad400638c183e6b3060fc18e50639c18a6063a1190ed985ed5dad41863
  | 12 => 0x419a40669419644730f56e13a7060cc197a772066b4e95ab0a81db41864061a03c9db06c1dcd3b11e0b88e2e666d15dd81a0b182a4b8d4819f13c40065fddbc19a00668819a30658819a40658d4811c83d018c189f59fec18317710ef0618c1838cba9549046b9c99dc53a93e13a4dece9534654644149c19712e8506d019744683be4362fc24192a15fa1fa8b64a932a04b33a66a0a95218058f4191bec54fb08187d2bf4fc6784ed003c0192b0e8153b00065e9da8197e064f4197f0ef6ed065d9ed0372e9a017e9767060addac1832437279061ade9c3ac18002e9d4812ba0604f72bb061e439419284e9b7c942a040065d9d9818f2065e0197a064e4197b064e91a43ac4c1fd0b9490668418bd6b62d0f5da039819a306288183228d95db439c1934065b02066065c95ed0d19e98fd8dc62644f506194ae5d90ae03a00065d41977064e43a9efddb2176dd2817e0061fd90ea42c17fa660dcaf93b058cdd6e8ca814f02b4b7ca32a059b13840065c51883910d50d9da1d9ba4c84241766dbae93b040064bc193043f2383690659818f401cec196f0e073c7a276173d73f00196a06395ce8196e064b4196f064b93ad0f50065a00372e8410e76aa76d29fed485da4b5e809ba818ed6f50fb0fc4640fd6710fe6be47c0bf001968064a8196a065ac196c064ac196d064b13a50ec2f5cb8192d201975064ec182c061d0193e4e206498715f981872065cc1964061cc1962063c12e92f05f7fb2a4241ecaf93b05cf43728ca010019640659c19680649c19694370b972a11ffc2060a12ed1dd2f85e90f90850fc5e58b45e1b8c18bb0b04b70019670649819684e44360b84b70f8063bd2d43dc18eb062e818a4063c5bcc18f3001962062f41964064950d42dc3a5ff9f81bc94802912c800658418bc731065881963065901965064901966064953890d02d99e8d99ad044f967c064ed9a59f9ad92b1add9f4da0186b0dba62805a853f802a588810f15237254af5240639d2c92c5cc018b64b36b80eb6ba0ed0a700193e064fc19610658819634bf43100edcb3043099d8d899e0d919e92a00064f0193d064fc1960065852f418205eb6e44b63624a72a642742600193b062d9cac193c062dc193d064fc18fe0658018ff42e0b0665201d9fb5cb419684f3064d59899ed3d5946277c5e07d7c0a5546280096523057ec025d49c10a609fc818215b84315b95fe5e1303
  | 13 => 0x419643a2061e9ae94e07dcbe93b049881964066ec1920433a63b90b04c86e42c1217630a061f2cca815320019be067812c44cc616a421066d87dc7e16f018f0feba9090447b40019bc066f41938066f8197f4af13110193c0ecba880419a54a206f7b20cba328040066e419ba066ec19bc066f419be065f52b04b9085b1820679819a3545cc1b018e37b006394b3262f3061f41b87a5eb01bc1ac0066e019b9066ec19bc065ec19bd065f12ac4b41964685061a819a21323b226e521daa46c1066a8192e066b54a801d884010eb621a90b041879061b8795eb81ac1a8193d0766340658d8e84900066d1e9019b5064c019b6066dc19b8065dc19b9065e129c4a5bd04061bcff16060c01866067856cc197e3ae26a46c53d0669c187047e5ae0638019aa066b8197214bfd14333600676a1576675577965e32b05cc920a5578081f18c8186c0019b2066d419b6065d419b74a53b906190edc7061d8187a6af4fe07e47b6b07e50019b1066c819b3066d019b5066d819755324a41261cfe53066f94c0197b3ab34453a7a8064062ec18bd00e9635072eba4ec12fc1f73ef2e9061cccb5e893eda0019ae064a819b1066c81971066cc19724a11230906ee06180192e066ed7c5bbcea0991eacedc7d94dc19a13b35a83b6066901867066a019a72d767b72d66f0019ad066b819b1065c019b2065c528048819393c183f066e819773a726327b6e9da41061065fd57fd06689cac187e66d67567946225a1f47780019ab77b066b019ad066b819af065b819b0065bd4b11f848033f335df400c840c16fd5a47fd736065d09806061b818721f23ea065a01866066986e9df53d9289bad1a1ff8ca0186b7e4071477556bc1c819366ae7787bc40bb02ccbb40066a5de419aa0649419ab066b4196c066b8196d47c0fe0668dfcdac446e93f12c183b064a5bf819733a323f7a66b5532065f019310659cd990fc36726ea5ec66aecba63904ec5afceb589c18610019a7066a019aa066ac19ac47a0fc3ae43d3ac670061ac186f1b777a4f347f65181df56bcbf51c51c927f32c006699dd819a70648819a8066a81969066ac196a4790fb06681b98fb887780f6066cc19703a023cecba90904877252e065e0192d06185f90197b331187b7a590c241964e93b059c16565219915981afa58842415674f352208847a061a8e9c1acea400668419a2063f419a5066991d1b842a829c18694fe6f306a5a96e60019a07700668419a3
  | 14 => 0x10695018a96b543173123106795ad0bdd89835d48601ba32109041a37865a32b04bc83619460156c75d864a04d659421a06a52ccac1eb3210906a53acec15781b72f8cac1a94cb2b0419fedcaeb3b061b28ca8156464a001a381ab00ea3220449c03fa8d41001a330608c19f5068d019af068dc19f6068e019f75261a807b067bee9084241066c818e8061bcd99e9c1e4896ea50c24100a94330418751fe1ff17b72cc241065bcbcc19f4216430a0548d086ca42a0404ff1a12cc345b8e001a2b066981a2c0669c1a2e068bc19ee068c06801cd7625066e098deb419ab0638419b72e92ad066e440c19ad0c8721804b985d8ffdbcc0067b15066810001a280668c1a29066901a2a068ac1a2c067ac1a2d5a94fb17d07051aad885888187b7aa066a01a35062faa1f65ac12819e52e5066a1fd11e51ccae91f14cc19a92ef00b6431061ee58a81065f15edaaff72d0e412b023f72cc241421b30b06a4ecc2c186cb42a04588361886017a32b01c0067f819ff43e6b56b40019fd065e019fe065e41a21067801a2257e4f01720652b00deada81dfc197d068a818b346a2bb7ea0cb962804ed90dc4065f4ab54a018242e00019fb065d819fc067f419ff066f81a2057c4ee1700637f70a32ae7ec67e77d068a01c91842c0ae5fa0d81ffcac059d5b82065f1dfd49c18232bf001975066f419be4ed16f63f065f819aa66b064ec0067e41975066f019fe16e061434062b01979062bd9a47b019eefeb93090419a813aa6b942a04369886010019f5067d81971067dc19f9066e019fa066e55d93a05a9d1af061cc193c0a8063fc1a20065d41a223b36c18ab06484183a062c419bf4c19b3066067a0de119c19eb46a062a074e5062bc8f8197d00753260419ee067c11b0182e066bd3bced9af4a9c58159c193c273065d59907ffadbe4ec1d8eb65a047f1fa2172e4e8185cb32a0518100019ef067c0196b067c419f2067cc19b2067d019b35701645cebc18a25ec5018a1065bc18a5230062a4dad184d378062f10ecc46242f19aa9a94db5ac9aacdbced8369d5201064ac18bd43e10e060e29f2cca8185da74a04dfc498ec486e80019eb7bb0659c19ef066b858137f97bd065acea418202eb06094eb1ee44f40067a819eb0659819ec067b819ad067bd5ac4fd242a06298f065a819f73a806281a95a80da08ac3bdcac843c6a636a37342e43f0649d2e90e8a1118818244e56b36ab75cb32a04371d5201062e818b77fb7b64277b50019e7067a01963066a819ab56813c3c1831310921769928106598187c3624274384327f9379462643b90b05bf1ac9a9800679019e50658019e60669d5944e4c07a53616b
  | 15 => 0x40069d01a75067c01a77069e01a37069e41a381e90bc4470c2067d01aa1064a819b173566e4e27614670f1069a80069cc1a74067bc1a76069dc1a36069e01a371e80bb07f4060818ef067cc2e41929067fc18e4066c1cd01a3d4e54e04e14e373c52b46652956f069a539d9e42bdd800069c819ed061881a73067b81a74069d41a76068d41a77068d97cc79c2e81f8f2457eb7f14690649019f2069fd0c02e01928067f818e3064b8186b4ab066bd2d5fcd8d5ced0e46f41a3c4ac47e4bf4e04e2065f818684bb1ab465068c1ba02069a12f93913946b02cc6fc2c45ec1a314b3062942a018bc0a74250629c2b9db80069c419ec069c819ed069d41a34069d87982e41f4453b0f00648c19f100cba8204192662e066b58d5384329c86014b64a3001a6e060f81a6f067a81a72068c42d81e8b141a664a600c87540418ff067b50adfb01866067b9f990d03214820166de965209040069a819e5060e81a6b067981a6c069b41a6e068b54f46fc2c81d877f80819ea064818a12dc4f01bc19a706989288a8c19eb7e36af068d82e06b199c66683f32a4001a69067901a6a067941a2c53c1be0b10751aea7f8ec17f6067a02b818fe6264b5068c81b419a552e06980a85aac19e9dcfba8a044e1ab0a846a71f6e5a810c762180400699019bf060d01a260699419e0069981a67069a01a27068a17954dc6e42b01c019f16818620679018fa068f9db019ec068f418267b94b2237
  | _ => 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem checked1 : empty (outer (pins false true) blocks1 16 500 16 0 start).last = true :=
  by decide +kernel


def blocks2 : Nat → Nat
  | 0 => 0x1004b45ac4b84bc5b43ac4c45b85bcf0dba988041a42983b83845c8290036ea0810fdba880448c4ec5803fb6a201dbfec9a044f3fb19464187dba6a0769fb1ac1cba651904369d0e0173a652a06e9f152c10dba7380400ff13d12013e12113f1220bd1231601610fe078552403842d165c5942d8032595410bd137c96510907f2594641edc651904031944c1ca965190520f212a0660e9078c965219041c01d948201504b5e12b0a00a687da96a0429838429c2f02fc3c43b69ce0173a952a0418254b042c1ba9dc1b07fb704241003c04b83c43c84c03cc3d04c44c82c01883bc30a51360b40a71290e90b7071c943219041b81d81b4012c12d0f012e0ac12f130071fedca19043133965ca1b041a42b01c02c000eb12912a0ed12b0ee0a90ef12c12d7490ea0a00043213041d95060112f06c12c0a00054211041941b4032ea4c106d066fa9651906a5948641067437652a041dc3e000e31210e41221230e71241250fc143b50c9d86c10f5876a91b043c0b0dc9648048002fc3f43803f83843fc3881f438c4804843e02f98442841d04941d950a01005432104032a58c10730740ed965321905a0a44c3c4021d0d010ee06d070fedc91907fb72424107200ca913043729ce01732a91b05e432510b05947242c1f9651090437194e01edcf96b0400af0ed0ee0b10ef0f00f106f0700f50730074321041cdb0f614321d0a01008742404381a7de383bcc87ca96a0400aa0e80ab0e90ac0ea0ad0ae0eb0ec0a90df0f00610a31c2ed00e03f2ea546413080e22800a80e60a90e70aa0e80ab0660ac0e90ea0096513043b8299c0043215043b0198d750dd946810ed07ea543219041a2ea7152c187ba96a06a5bd52c1a96c54b07b73ea6c10b8fedca59065b29528100cba5304f87ba54a042bc007a0b80b907c0ba07e0bb0bc0da9438042d5968388e0bf087320804021cc9010d87328043a1cca01642e150c842410bc0872108061f6e5a8111a3fb6ff26c10edba8804006f0ad0ae0710af0730b00b187dc96a04e3c1b61f729a813ea1ee5ac10b2fedc9590500dcba8806e9f25ac107a4a9b255281a7c954a05d0dca72806e9b256c15000640a20a30660a400000bf0419c290294032594c1432651b04c9d9468100a8763041a4297fb7196410b964380401d0c8c10a4ba7dc6b0403259141c96f54b042e9d0e010ba732807b6bf26c13a1fb69a810eda72805caa5068172a651a046fedc51904e964c51b06507142c1076410804006b06d06e06fba6dc5b041c82e990e01129b7152810019c1a01a41a81ac1bc1c7150c8641edcf54b069f715281a7dc43a07fb714241432c50b040000000f05f000003f05f000006f05f000009f04000033c179ffedcb5907fb72e641fedcba907fb72c6410c765480401d95101761f2e5a810cb96480432ea6201fedc76904025d90016ad50c864195432190403721c01974321904361d0e01b87f54b061ea55281edcfb8b0470dc873804372a6201a95cb1b06a72d5281361ea50e810000000bc1000005f04000023c100000df0400003bc1fedca9907b73eeac1fba9519041d950e01432951b07d50c86410ca943806ea7d52c1
  | 1 => 0x11b61e21f02ab27406c2792771b71b81f61f10a5347e83f72e20187dcb6a040372e08126db2552810fadcafe9b0436d90e01716db7e96b076dba56c112c72b651a06df2552810e6008e09d89e08f09e49e82947b07e07e89889f81cc7c09a48847c47c88b87cc7d089c023727527623927723b2782790a400edcb5047d8987b72ea6411f727b447e5f87cba6a07b6e9da4127b2641f6eba5ac10cba728047408812251008c09b88c49bc8c89c08d09c49c84c81f44947c07c41f81a87948e89d8c1f406b1a31e71261e11bd0af1ad261504a032e952010b8446e46e8321cca011bc129239608a6b954a041d69ee552810ca64380428828c1c07eb69ba56c1edca65907fa5442412090089c99499899c8ac9a09a41d0494329d0a011e826ca87c96b0769fa5ac1edca769049afa5bd52c10fdca880772ffa6c1008f48fc88888c98098459a1ee50e8126426522f1c8d001fd0ae23b23c1ff23d22022123e23f0ff06a1ac0be1621700098765046c45dc8989888c069c3fb61e0117a06c0b81a826307a22b22c23187b954a041b772f952c1ba9510907b72e564123e862951b058ca546c10cb9438048c08beea7952c1edcb509043faea201dceba8a07ae7d52c10dc86280763ae5a810d863280618e546c186cb43a041d8c4201431b50b0401e72251e92272282291a71a81f100764320420c5c45d402232251e922622712c22b1be1f61631fb22113d22c0079088888c7988907a089489911a41a5486985e48a85f06a05b45b85bc5d45c418c6f4585c1720bf1770dba548046c9817fdc9e54b0402990c816803725541edc95190436e90e01edc510904891caa54681ba4c51b06eb250e8100ba9510436e8ca01edb950904ca904281641950b0401b41f21f31b61f41b71721b81f51f60b606706806417616912f1be1fa06a1741750765108044bc5a85807ed21ac130177126137c96e54b04032590c117800764260771b952c10e107621080419c036ea0010680a5244b84b01c84ac2907a44e04dc4f02a04ec29ae9b152c1ec6f54b0436990e010a60a80aa0dba728045e1ca990681da6ec5b045e3fb1442410069478c69879069c7946a079879c6f8032ea441edca509047b181ad1e906f1220781301ebe543219050ca946c1962a51b06592946c100a964306a5b952c1dbae54b0772b952c187ba43a0436e58a0116c063123db9e54b06506942c1ea6f54b04491cae506810640dcb7280436dcca01b7ca43a040171000001f046b85c46bc5c86c05cc4b85d06c46c81cbb25946410e9edc965904032e588112c0a207107200b87630448428c2905d86c80372e5410710b800fcb950428c39c5ec48661f71ac1b87dc6b041c43fb662010fedb88041c028fb65946410076436041d8c8201c963219061ee58e810db9638043f658e010e8edb95190403f72501476ebb26c10bb0ba95480418c02a594c1ea9651906596946c11710fea98807f7284241edca51907fa994641952a10b076dfa9ac173b952a0436dd0e010fcb73806df295281
  | 2 => 0x12f42f533233313e40d2b12b213f0691a62a62fb33700ca96604ad04ac39898c5b4a9c9f4ce05bc9b45849bc58c02a59141173a943219046e05a85e49cc6f49d06fcc883e1d0e012621e027c0ad27b17ab6ca54a042cdcae946810affea5109042c36e7a96c196ea54a05cae5468187fe96a042fc02e53242e81e71320b01a00a30a600c88c8cb98c90c94c98332a1612f57032a552010ae07c00b88c88b94b98c907904bc89c1e442a40a0261648869d0c86410702792210dba74804285417b00afcbf4bf8bfcb889f4b8cc80c847844b08901d8a847d87dcc941f48f88e560c7e0bc09dc2ac3ec8dc19fa594864106c2a707d07f2f422b0a11792f22672711202782291bd22a27a486e402bd2fb2fc2fd2e027b2e12fe2ff1bf12a237505c89fc7d07d4c8c1ec025504412740a80f82342392ed0094211041e81f0bc45d821d0c2012ee07f26d1ab0fcfdc921904286eb2552810dcb7380402e9cc81203d03e46c6e9724ac1432a91b049c10e948281cba910904025440c1652910b047f46bc8e402af2ed2ee2ef2b22f02f11b10fc18bd41b41ec1c05a81fbb6ea4241edba919042e9952011f8651a90b048d07e002aa13b2e82e92ac2ea2682ae2eb2ec1ac224382bc8fcad0bc07b47b8372e5a012b50cb963804ae0ae47b81cd7964321905b16416a2362bb0ad2bd0b0eba9519047cc2d82dc593fae54641986321907a58c86410b70dc863804c0d8643804c86cb54a0402d944c1edcb51904027d2bb2bc27f2bd2a023b2a12be2bf2322e31e01e12342ae1e333b72e42414829880a300ba913041c078832e9ce011e62231e7e96510905946e42c1dcbe96b0432d94e01009d4ad09dcad49e08cc9e4adc5dc388b060104a88dc8a86b01c7b6e1da41172183a0716c241c41bffa594641071074073009c8ac0ac49d0ac89d4accad06c4a949f21dae46c12a01c9f402702ae2af2722b02732b12b22a46c49469cad87ffb72dda412a01320cb74380432e55201742b91b07b72e4641009a8aa0aa49b0aa89b49b8aacab02dc8a88adb1c6bc8b07fc9d0ac08b82946f47a47dc9ec222154360a81a1bf0af1f8009a4a9caa0aa49b09b4aa8aac5ac2d86b8ac03f88acabc71e82211f62b10e8542948cc8287cc7d04907dc7f3b6ea56410a70ada7c943a0402e9c8812210f326df250e810640f32802642a22a32662a42672682a52a61660b12242250b2546a43e47e49b8aaae1f25ac122707e
  | 3 => 0x100bfccf4c80cf8c84cfcc88d80d845b1e6c9183329365402b8afcb809f87d0ab05f89f06f0b8c3d49c8500a9647046885c511c4acca469c9c8698a905fcb00bf46b8ceccf0bfccf4c84cf8cfc7fdc6471002ea58c11791212b12773263620ab2bc2bd16a2720752a936417b32c32d1b90076326043b848d916e0fd1241a43621271262aa36412112912b12c12d12e12f13007b13113207c13312a13400bed9087bc8d01c402f93373382fb3392fc2b733a33b543589cccfc2a09e09d87887846dcbea9b049f8c8c2a49b002f73352f83362f93372fa2b533833959306f1c6b08b88bccf4cc05d09c48c09d0ca09d87b06f402a544c11bda965109048c46f7b6e946411e02611fe2311be27a1e123b3281e327d2a31e51b71e779ccae86c11e3edba1090478002f132f2f22f3331
  | _ => 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem checked2 : empty (outer (pins true false) blocks2 4 500 4 0 start).last = true :=
  by decide +kernel


def blocks3 : Nat → Nat
  | 0 => 0x10e874280402ea58c10780c76548044c61f6e5a810dcba8807fb71da410dc742805d3194e8174c953a042b82d91521f725a8106a74a953a05d2994e8100a7433046a402ea54c1ba4c53b061fae9a81fedb959043ae90a01ba6c53b043b6e9e0142a631a06e9b716c1963c51b07fb714641007946b07a85dc032e9d413860fab74c53b0481891c01e21a91e717474b963a05d2a58e812802a1d8c10f50db7428054fedb76906e9f71ac10edba880401ba1bc1a11be1bf1e01e116000ba966061eea5a8100b87630448c02e9d9c1fca965906a5b14ec100ca96304032a5941ca96519044802e58ca01964c53b0509d94681ca63219061ee592810ba74280421d0ca0174ba63a069d314ec10eb742807aff29e810069469869c5ac6a05b06a46a84dc6b04af72e1da41fedcb0907fb72ce41fedcba907fb72d6410b7fedcb19040261d8c10b40ea00cba80045945b59a97b96b043ac2b0372a5e0100dca84042d04e43721c2010dc87380419cb540254c8c107e0bc879320a0432e54e01a9cb53a041cad4c84241fb53209045bfb73ed6c100fb9550590a4c6c1681f1c004d05c84805d43d0024c84c113776ea4c8641066121d2a4ec112b0fb185a03a02faa572c2c120016c060fedc65904032994c1005a04b05a44b45a83e05b43b019c32e5920112f532cb1b042c070b387a953a04032a54c1a95cb1b07fb7256410bb64dc93a042fcc341b028401601241611251621650e413600fedc50449ee54c86410fd0eb0a8a6cb95a07b1be56c1edcf95b06a472c2c10a70dca648042b193714e810ec6428043b590a0164cb93a041801d401321331340f81350f91360e413916306d87a654a044843ec1d9502010076542043eea572cec1a65cb3b04321d520106b87a952a040372990112206a653cb0b04d549210a06a4b2c6c10e7875a92b0448c1d48420106b652cb1b06a4f2c6c1076520804900532000418e4cb2c2c1edcfb9b04c65dc93a04d003fc4803904842bc492e4c84241321cb0b061ea4ca81a93cb0b04188185972cca81fb321090403ee4d41edcfb3b07b7ee5a8165dc32a043b595201003c43c83cc2dc3d02e03d428c3e00372e901edcfbab04383fb72a6410b6fedca3907fb729641a87b96b042dffb72e6410e000fba95041eb73aea2810dc87280429910f8879532a07ee994e41fba95390419c32a54a0187a954a042e9972e4e810b565cba3a07ee4c8641fba931907eea4c241069874932b0550a4c6c165ca32a042dc1d948601521930b0400b907d0bb0690be74014c84c107e6c2b001d95101ba5321907ee9486410764328061d294ec164ca53a061d294ac13861c1adc9532109042f42aee9be56c1642a91b0432e99201002b840c50a7187201f400ad3d960197eea54641fba95090590a546c10a3f53210904c86542c1ba9f53b041d800a52037190a010ca6428043190ca01dceba6a07ee990e410018828028400003bc10cba5280432e94e0106100a5321054caa46c100ba95507ee8c8641fba9109050874ba3b054ca442c10743208040070581cc1d0000033c100ecba2056feba6590403b72dc1feba909059feba929059feba95907fb6ea6410cba638061daa4ec10ca9538058caa46c10630763208043721d201874a92b046f953209054caa42c1ebaf95b0436e94e0101c7800000fc17800001bc179f06106b0cba98804032ea5810dca988043294ca0107654280401950d81feba91907faea4e4187cb96a07fb729a41feba5390432a4ca0165ca93a04321d0a010ca6548061ee952810dc654804029951c1542a91b07b73e9ac1a64f93b041d084201f932109040000000f04000007c1000002f04000017c1000008f04000027c100000bf04000037c1edcf98b07b73ee2c1fedc86906e1fe5ac100987650403e595410c8654807e54c8641f986539041d94ca01
  | 1 => 0x10ab3331be12e1e50a83351f684a653a045f0210c820113206206641b0fa00c8cc98ba8ca0ca4ad4372a1201238a87c96b05b0dba84804294ae46e596002ff3212e53222e63233243253261671683022320f716b3441701b73870e35cf0e26104c032032232400a9635072a594a41009632706a4c84241007652404a2402f82f92fa2be2fb2bf2fc2fd2fe2ff27e0ab741e0689c22b00765340401d0c9010bc50c9d946811680eb284f44f836ea62010ec160ca96509046afb6ff2ac128b1058c4fc29c2d41d884201172a58864100ad8bcc0258c8410b284b962a042c002ec2ed2ef2b32f02f12f227e445a05d81b01f88c44d88883d070aa74a932a04d0b60b7382fa9f194e812a30b72a21ab1a30b9b87dc6b042e83b6e12010aa00ba842042882a898c2ac2b04e002e62e82e92ad2ea2782ed26c07c07b34e0a91fc0e20b8008432404b381f02c81a612a54e81603d4281a07e6c1f43ac02e32e52e62e82e92752ea2690096513044c84f802ea1d411f422d12a0e92305992a54e810ee1aa0dca748042a402e9d08100af4afcb80a90b84b88b8c9bcb9098c59e594c86411381261f20b80e40095435057071070fedc539054cb246c12b60ab0dc954804032a55c100c965104032e95c100fc655072d4c8641eb7fc6b04412c1290b674b953a061fae5a817002af2b12762b42612b62351241ee87b954a047907e87f4b0f7ba9dc5b072ea546410680fdba88043c48981976e7f16c1edbfc5b042c1936d4e810a91755bb7ee9a81a64b53b0402a52a726c2aa2ac22b0c7c43b83b07d32a590e410c3e402a326a2350ff1b90ab0611aa07e08742180429002a12a22a32a42682a62a72332a822712b0fd0eb0e32ad1b71ed07d0a90ecfeba76906e9f25ac11ee0e7cba6439043aea120100c96530619254ec11340e00e12c40b70790a7432806e9f152c1009e08fc9f09f88a8e3492753f254c86416036e54e01581f7ae7f16c13436190a0187a642a0763ae5a81073009c49c88e09d49dc88c6d8032595410095321061da4cac12c69001d90801c53210907f14c864100fc95504b281c7259086410ed874804bedfba8a0612a54a81ba9fc5b04026622b26826a26b1eaba9c53b046be12a4ca811b10b40db964807b6ff26c143f25942410b20842108046e8c85942c1c96f53b042b402221f90b93208040258c8c100b963404023723923a23c23d23e0dba748043ae9d20107f1271eeebafc9b042e9d52010edb74807f2594641b7dc96a043c7fb724641a7c953a069d7246c1a65c91b042e9cca01327510a042e995201f96510907aebe5ac1008988a08a47b48ac6e08b46b01ec5945c81d950e010e4fcba959045cc03150d410e4075b87c54b04fedfcb8a043b61ca01007fc8848887986c48986941d8361d0a01
  | 2 => 0x403b33b53b637a3b73b83653ba33907d0bc06460884b988bc02a1d9411f42e82fe1ae2271fb0dcb968046e4c8099b2e4c8641132864a93b04994cfc70f51222ee00cb953046ac48c9bc6b8ca46ec6bca149ec9c1936e4e81932c50b04783fb7142411e20ff00eb0eb8ec4cc0c34bd8194be4e00ea4eaceb0eb4eb8cecec0cbcee0188ce01cc1a61ed9528127837427006a0693323a287ba64a0437294e0137d2fb0f206a0f40c6981b4e06c3c1ac9c469c9ce1ed90a811c900e90e98dacea0cd8eaccaaeb725681b6dc95a04ae0bb87a036d90a012f0edbf95b043e49b7b7f2da81edfc96a06d9324ec160037c37e37f3633a03a13a232e3a33221f31ea07c087e0abc384d1be2b21e507b1743720781ab1a40fe0791f20be1680bf1ef1761663a933d00decdf4df8d88dfce80e84cb4e88c847c8380c2ae1f71e90650d7654804ac029068878d91d706e06f7c69ffb72424116b532c90b045b47ac5e8ce4e94983b5fe5ac174dc53a043b5d0a0100dd0dd8de0be8010c80810703310874208047972e9946410ccb87944585c44a803703723733373743753763222f6062102d41e4a8c7b0a98c801b41e81c88945e0898cb85d41b8621a60f0ad0fa4612e98e8132c1e3fcba91905316e12700db4dbcdc0cd0dc4dccbfcdd0bcdf2a01e90762a32b917522106f2bccba9219045c41a9736912f32c0a82612a58e810fc00ca96007258c8641060c953209061298ca81fc93219042845f04ce99314ec158036436732b3683692f62ea38021d91c12760611bf2790dcb848042190ca01169241f83acdc0bc2e9b256c1cba910904ba612e94e81cbaf95b04c804f4e0f687dca6a045a699324ec1fedc93904033933c33eba9c95b044d6e1f25ac11f81371640f000cd8ce0ce4bf4ce8ba0cf4af09a46c941ee7caa45e09b0a884c84f8accc07c2a5cba9509049d01c81d86b090858ca0b71620770731f606112812b00ce0ce803258dc10dc6328043d83d32e9942410fe0eba64804032f3322f63333343352e13362b51ff00a9653044986a81cd72611702641a5177136304f48283610ca01069280361d1010ef13332a27fc9321090431700ad17100c9635043ac5ec3b03b8032932b32c2f032d32e32f23c06c06b0f40f50671732e20f6123543e003e58d410fe1790fb0ec1e90ea0f900c9cca4ca8bb8caccb4ae4cb8ab4783b73e5ac123906b1a216823c071
  | 3 => 0x14374ac3252f30fe3754d1c4bbad9724ec100a653306e9724ec10dcb648061f72da814772a154a932a04029509411c3d4eb4e844989c0032a40c100ca913051d91e51e9486a42c1321c90b07b73e4ec13e13a7011e91f11f51fff2ea424112a463471474321a90b051d21ee8ca81cbaf93b04047347647742513a12e2a037a274011c91d11d50e51d91dd0911e43d4bb803f724c13a743d3a00e1279109f8dd08a89c8de059c3881e11b9976e4e8107a0bd2312b60eeba9dc1b051991a4046e470471435472420475cba931906ea72cec1cba930904e841d9506013b6436541930b04ebcf07641080519503b13b05597724a81081c900684cab40469374ba9c32b0592a48681066921c30b0404624644654294664674683f44691e700cb962047c9e078009653304aa43dcaf08b4dd8eb10b0be49a2a1f71ac1cba95390500733c1d90860132d2b237c2e5930cac10773300095425050e01984b325484241cb32109044bff0c8424164a932a04dfeea7f0ec15c6c09f0d97b6ff0ec165db32a0404344374383b913e378874b93b04032ea5410a2010c0fdd0d8f8819c7a46bcd988dcb1f1276010bd0c10dbb7f2628100eda84050e726194e41edafc9b043619520100da9640763ae9a810da654804188042642842942a42c3b81ab1b77402594d41965c93b04998af76ebf26c10bb2681ef74a632a05d2a54a811c4deea770ec1fedc30907fb70ca41952c30b065970cac12fb00fecff8ffd08108a4cb042c100c9323041a802e1d941fedc10907b70c8641865b93b064cb706c1ba6dc3b043a19520122500eba64043fa1d2010eb654807a3f6da81b65d93b0403ec3ee3ef3b33f237e3f323fc96530907f2594e4116f17b22c3203b6421530b04a8963281ec0087424047b07bc21c842011fa1a8cba6539048b1ca99468122a0eba7280403e33e53e63aa3e73e93753ea369074208fd106a2f932f0b10ba1eb168332009653704e27b0096435048e051a174dc63a04323306c1ffed7fc6b047904b08985d403be3e13a53e43701631ae0fc2202f427717f22322400ef4efcf80f88f8cd8c2e81acbc01b08c08b48981cc2ec03bc3be3bf3a33e03e13e236e3e33621210e506d2832382f23280e607716106a0b937a1e42750764208041cc70f317306a17b22e17c22b0f40710f500ee8ef0ef4e84ef8efcf80db0d801b838c82362241fc2f00753c4fc5ac7890273073188c421e117b2201ff0f822d2301e812e2232210bd1701fa12723412900ee4ef0e80ef8efc4f8021d91411bb1712710076422043bc5bc03b6e10117617700edcee0df0ee4ee8eecef0cec8a8598c84e843ff2550864132312022612216a0fb126
  | 4 => 0x55a0cfc70a906512e0662e60ab06700feb95055fe965390761fa5ac10d8754804cda1d6a4ec1281905a4bfc49005315335344f85365374e353800edc8704ba4fd1584eb09bc5fcdc91983b21d20112b0a140cdfb721da411251f833b2b007f00dcb8007b72546411f32fe0671ed281b0190732632508aac188052d52f4bd5320653fd4f787a632a04be0e1640c4a509d4c68126b06b014a94bd2b8df86dcdfd3d01ccd075f96310904e012b0df5f2f20a533674a532a041bca90ce90a94c681014994a54abe594c641653c91b047f13e405205225234e75264b25272a50e0137c965319072594424124adc3e8de88f4d810d13a8edcbaca3253262732bf0ef364421510b043e0d884d8c846b04e84dccc1094c428112ac96310905ca98c681013e53ed3f13813f93fd2ac032a4cc1368feb8769044d4dcd0b46f8d814a0bfd3981c042b02fe32412e965c31b04adffb70c64133b0f6013d12ed3e53e929803b6e1812f3429edb8769046f0036ea0011280e3013c13c93cd2dd3d53d9289612e36c4234263635212f860ce42bc2f86e8206906a2f01b72a92fd013bd3c13c92d93cd3d12851d661f25ac11b81ec36a1f933042400dcb8204bd4e8c9bc31b42fa2a61e20e00d842180469caac04eb4ed4ee4ef4f147d4f24711e93af4fc36722b1f613a0e72f33a175c2438862ae1262e1294ca8100a65420468c1a03ae95201f96321904b8404e64ed2be486ac9fc4c5947f06300dba640436d952010138d39d3a51d53a84b02fccfc88c4c84b4bad5082e8aecf1a83ad27c0ad5d3846f004e44e64e84e9ba6c93b042f4ece58c842412ae0bf2222aca75c93b04ae46e0e4bd217530a069f24ca810ba72180404bb4bd4be4a24e146d4e2461007432004cd83e0fb4bf0fc1298b893af2a594e4107823b24abccbccc08e0af03c8029d0c4117d2e517f160ba4c93b069d324ec1a65c93b0590dca72804ab03c03b83b1086a42c1f96530904b9cab004b14b34b44784b64b74634b812a3a13752ff17b0ff1ccb4480f9d1f4be9388ac4ae43b0ab8afecba99044a8fbe196a4ec10a6d8ecb6a07b63e5ac1292e84f9542190404ab4ad4724b04b143d4b212437b2f90f93273e12f44bc2b306c0e606e1253ea6831c04ac4ae4b14a73f61a006e074012ad2b12b52c1d7ff2ea4e41ba9c93b051ccfb45b81b5291a3f03b63ef129221b65c32b041c41bc04a54a74a84a94aa
  | 5 => 0x1116e489489c05ef5f25f3653c90b044e978cb9805ec5ed5f05f15704601e64612792715b60e31350ef2742e51372760f122b631c90b0405e85ea5eb5af5ed5ee57a5ef56e2614b81a94ac2b2313f96d179fb73faec10feba880403fb6dc100fecb704fb02e08d3ae994e41339edfdb8a04523c42b1a51b000cba93054804e44f51dc5c49915c4fb93c0f893913a04e3b24c82411e722dbaec95a047a56d85c56e405be5e05a45e15e25e35e45e507317f07b1264f52a85aa07d07c5a827d06f3eb4f3105193c88dcefc724a38d16a2ccc49801a0690f4ed5bb4114949934ec016f56f96fd68d78169178578978d79158d0e41f4f8d4a56a48b4032ea4415a65a53e552b4244254f15adfedca2907fb728241fedca19053b4ec41b8032e94c1b87ca6b04032e88c100cba33049d21dae8ac1783ecef97588b50a419c7d01cc1c8ae0f84ed4361cca012c4fd7913bad9728ec1b95ca3b044c4c905dea55086415ad174321ca0b06a5484241fa3210904ad13d7b73e8ec164b932a052e72e7e8ec14b922c016a96ad6b16b56b96bd6c14bde1e2532ca1b053d01821d254ec14f687b953a054da59294ec1fa53209051edcfa5b072e7e96c157f46da964219051b87f488ed9314ec10168568968d695494fd9a5105b04605ceac057e5a05655a25a35a45a552468fa13a96bd3b56964ca3b04fc8fd0e85d3294e812edfa5321907ae7e96c100fa65504ba7adfe9ac13f2015e54f95ed5f15f53f4a8949525a82c8965ca1b06597282c13e81294c842412a4337962ca1b04a9c05395764f896ca53a048d0f88ab4cd4cd005705364f622e0dc964804df08bcca3ea590e4130056f5705345715734f342e3002a595411bffa9650907ea594641a95321904ef212e54e812a432b4e432ca96f53b04ee0056652c56956c965ca3b07ea594e41edfa98a07b73ea6c12fb36f0158558958d5914a159559959d3cd39d1d01ac5fcef4a4775723690032105047b93c01d4c82010a710ea01a02e0fd14b88f4722606c2f212d2f826f06736636c3b217632232084a962a04e9258b0c6c113e069014f14f94fd5815893b958d3dc4e0b42e4fa287d01d8da48dccb94d18cb246c100c653504053b52053e4eb5605361e84a53ae3ef17f3eb0ed014e14e93fd4f54f93a94fc5d8ed01a51b94915a4d80ea020f93a11b14281260a80fb1732e91354771b20b01a50af014dd4e54e93f94f14f53a54f8e9c1845d4ecdf46a1a646d4293a0
  | 6 => 0x1ed7fa6b04be8bec06706716356726745f43b84be4ba1b65274e54e167f4e42fdca5321904bec44ba4e64beedfca7a04be0ab4bdd8cb142c12e1019b18c19b59b99c19c4ec6a5b716c13ff2f00eda98804ed7b6bf16c12a974da53a04bc8066566762b66862c66a5f766c5eb4ba5a45b15b44b70e93ac5793b962f4ae3e2019919998a999d8ad9a57d99ad7a8cb82a01a14a15e96c01a41f82841fc2801a96cc1ac1b0ad05e1190ee803b6e081dcfeb8a057312dc3a874219052a86a12bc3d18ac4802a51b82bd1882e405f25e60a0093d835f0019859897c5998ff47cd8ace99694ecd5f8063e6606616256626635f06655e44b35711cab56a90e81d9442015ac2af14e8d5f2ea544241ba9ec5b053e8ebd6dbb14c86414fb2b04355612b62af2b14fc5270138cac4063863a63b63d63e5ea63f5be3772b152822656b2a75a44343ad2e85a75772b237e1b04e22aa4ee2b05e8018dd8e58e98ed8f57a58f96f52b8fc17d91e4af90f5190ee51813e10a4237f4614636664ff6642e22e12e3018d98e18e58e98ed8f17a18f56f03a92a4dd8014c854137a4272bd52747e78dbc7423ba9c91b0559c014c40c10662f837542842787a653a04cb821cc420132ea73c91b0509d0980632635636428651c90b04ca5898062d62f5f46316325bf6345b34a256c57957c0a94760723eb2f94285aa534018b18b97cd8c18c56f98cd6c825784283ab62957b4a13e10b957f0a837247556b0713ea2f84275a9533018b18bd8c16c4cd821fa57027c018a98b58b98bd8c16f16c1284dbd7a4f8d1b10dceb3fb724a414ea3fb2b10bd00cb923049ed1c402a5d9c1421dae4ac14375391aa2eb876a90b044321760b0460a973280406225e95b45a83323e5538a62c91b04cf4cee12e98a812fc2e10188e5cc842415713f43f142c360017f57fd88179188588988d6bd8918b8b9d384185643f5334ef5ea1f91be00fecb50566403fb6d415fa0ecba88043b2e12012693f9716e0dececa1f2a5a813e617942552b2bf3ea2a02bd27c17d0f63459002d950013ef1f10edb548044d852883b913717d1f533813813913b13a5f417e2efa7dc32a07b6be5ac10eda7480405f25f45f55b95f65f85a484b532a0588949c7b4cacaac2dc4aed7718e812eb0039dd0aa46c1130330017bd7d0236c226
  | 7 => 0x1edc965904ad52993c5b850ecd890800372e54100c9535051f49a93edc90db4cb806f46b86f56b96f66f8152d958c26bc6276261a21ae17f72301bcdbd5bdc8e54f9c8929806f362562413713813917a13c01bc5ad5bc9ad9bcdbd5bd99d528074eb72047966b17c4a44351438d5991b83092cd5814f05fdae589006b46f16f417a3fc1356b801bb5bc94d8036ea4c12ed2e20c3e806b26ef6f14ad4b04af53c01bb94acf85080f8006e96ed6ee6ef67b6f02e506d06e3202e600a9633056e0ef94c4b8119cba4af8ff83d806e76e96ad6ea6ae6eb6ec6ed6796ee2d6ad1b0bf468cb914a57f56e4b8e59770ec1fec6539057e6e9fb1ac13fe37cda7ec6b05ab52c48add52c2e418ee48997a88a03a1c86010eea7d932a04184aa819bb67f0ec14b8baed96a0406be4a16bb3782ac0622ef7806bd6bf6a36e06a46e16e366f6636ee3e746246e4ff5f36284675763f76475223e54b309280fb4fc4fe45ac41253ee6a701af9afdb81b891c50332965c50b0440c39c88006ba6bc6bd6be6bf6e066c3f752337043f2bb4fc3a642e3723b15730653306784ff32f47947d217650a04c87142c11fd0e401ae59f5ae9aedaf58f401d8c8813e236e1611b90fe0052103059fd1e1494fc4dac06b46b66b767b6b86b96ba6666bb63a43946556d4f65ea5a66a04f93ee4a232107052b0652e546d4fd87da96a0515263f21b64a3965c51b046f509caa13b46f922db8c1d94c20143b0053101052f8fb55b82f8eb428062ba532c10b06597042c1a7dc53a04c9d942814a201ab5aca9cf706c157c4a04784a1a75dc1b0406aa6ae6af1aa346819d29d770ec10054213042d32594864174a652a0406a36a56a66a86a96356aa6294284344ec33a4e566f53c6742f04e87d3e53e8cc8af1388d6b426400c653304690ae0ae4994fa469cae89e081a82bc87eda6a043b69ca011a772a951a0432a11ab951c30b046a418806a42aba65dc3b051d0067d67e6a2a74dc3b069f71528166527b542c30b04067963d67a63e67b67d67e5fd3bc66142836e5e33a12e34215e64ee4a53eb3633be2ed4b20096503050d13bd3a12c078c2e590a01076310805085942c1931c50b04ab1caa4c681019c98d99cd9d19d99dd7d8d8d39c35312f747663a1214795a50b85a40fb12b4e36a147a0e90f50f60f80ee
  | 8 => 0x51b51d4076476672a76772b76976a76b6ea62874f156b9ac162d0dc02ea58416b21ad42dfeca659057f16b53cce0eca988057e92f91991e56d91a540f447152447247501d81d89c9dd95d99bc9d9d6a4664b67672c095a121d2d90a81d53c42f8eb55903f0073f7617627267647656f176662360a5b25a16756ab72b5674463a90ba4b51a9429ca64219042e81a938c2b54b8f5f7fec6519055e13dd54755a2b87ec6b055d4f0b90a95285d4a4073b73d73e72273f7607616ed6e15a45066713ab563343f72e20117f4b0cb876390508d9b1bc81952f85437297c9cd93f13cd1c4c9c7f11d4c0f73ef3f14300a46f7007632605b468264962c51b04ce1e5724f6492acfc9490fa0ca1da007391705b20019021007347367376fb73973a6e673b0602f4063359a9c801855f65508424123753b148d92a56981a03bc2c54dc07327347356f97367377386e473957b08b78bc99a19f92c5f2f66225a710bdd2a0cf5c33301cc5ccdcd1be1cd9cddb8dce1add0f15e8fa0a752d8bc55cd99d9f5c8aebf7268115d5e937a1c03f72d014674a50fdb848055cdb9c18c3b0232f5c1941c93e8d941a13ec901cb5cbdcc1bd1cc5ccdafccbc8e493305f1192c87b9c6a963f56f663288e0cc8bc83f72a20100a964205cf01cd9cc032ea0810fba64804d80a2e806520d90bfd1c05901982989b84dcb01ca1ca9cadbbdcb1cb5cb9ae9cbc5b03957b15a98f9bd04b458c5904b92b4ba12e5aed1f97851815b518403f6e1011660e500feb84041cca328232edcf53b04ca25970c2c1329954c32b050ad8899ac2fc6327521c30b052843f61d201419f41a41bd5a9cc8998b88ce259714ec12e32f6467320a7dc52a044b406e54e142e4321e201bf5bf9b8dc81b91c85c89abd7633190ddbe844e05224310d2c03e16c4ffee4b286c16e616401b850acc42c6e501be9bf1bf5bf9bfdc81ab1a8158d2f52acbecf4364b96b53b03b23f16b8fc9320904db8bbcdbdc46d72a4364a301be1be9bf1bf5bf9bfd9f8729584bc8be4256f47730cbce72967401be5be9af9bedbf1bf5aa5bf99f42cf6ea1d2415ac
  | 9 => 0x1060b4182f060c1fd018337bf060d10c86a84e4fb5d8dbfd7e04e8369d5201634cba753906e9f0cac136d0da7218040060a0182a7ee060adfbc182c060b9ee9eb83957ad1c44d0fa0fb169c2d08420173d56313406552857d62f2cc53406362c5374be4bd2ea06a0f14bf79b4e1060e10f844d0b29930cac14036e992014600018247ea7eb060a5ed8182b0e1254c76e7b0ec142c73942f00dba8204fe43fb6a201da6ec3b04fea996e4ec133b87dba6a04ced6dc3f8c3f7357ac07fd7ff7e37e40608418237af06091e8c2e81d98916f43fb6ea015295383bc006432404f811a9289cc5bb4ba43ed4ec96439040372e4c14fa56f4d88555290096213043892b4c6f3060a5bd10bc5d212994a814323331f5fae9a81333fec32190578aea7b0ec1b65ec3b04d9763fada813e901fc5fc9fe2ebfb26810fec98805fef63ee9a813e33e501fb5fbdfc1ed1fc5fcddfddcc03b724c13ac57d4aa7220f95764ac5f4529561114ac6cc6c18fbfb1442415abdbfec9a0407e97eb7b07ed77b7f076f0a61af4a75fa4706ff2244a906e5a95f063b00d8742055f83fb5d201573d7eb96a0407e57e67e9777578876a92b059e11e407e37e57e77e87e9658b027f472e144fd3cd3ac07e27e57e77e807fec96539055987edc6539041c93e007bf7e27a67e47e507c0eb37f6280c3b13cfb2588641101c072f201ef5f81e91f85f89f8ddbdd8c3a4df55b93e58983a959c8891f00372a54114baf6ebb26c1edba959042b5d4f7712e7b2a1da4101ee1ee5ee9eeddfdef1ef5ef9da81d41a83fb6d2016200e353c63a6ed4ef458f12edc65190403719541b87c62b053805e3b71442413ed1b107d972c51b049d6d365ca810fba84806ebfb66810a0d97e53b0771bf96c1fe532190407ab7ac7ad7717ae7727af7b07b10685b047e0b753036b6d8b82e1446a1f5edca65905dd3b2a596412f14ae5f90657ba0f94b14b50db9628052e064da4e0b8dc97a07b7188641dc6ec5b065d318ac116b49001e8de99da9e9dea1ea4180ac97b2a5b196c10ae36253300db842041d02b94ac3fb61201dbfecaa050fbfb2596411761fb1ac11eb1f81f6e7b16c1fec530904077a77b76177e77f72000ec655052917f058002e5d941b87c53b042e5cca011e4a97c53b0763b25e810ba9748065d314ec101dc5dcdcdddd1ce1dd5dd9dddc8dbdce3c1f4cc52b529508c1f8d73bedca639046e8a903fb6e201111fe1da8cac147600a3215043a466b822977e01db9dbdccddc1dc9dcdbca58a8c6c1962a51b07b6e946414faedca31905ad10ac891addde47b13cba94c8641527220db9ea5b04076776b46a476
  | 10 => 0x10628daf07908c9ca96e18b42d94855b9afc8cd7d8eebb25946410b666e1796760b2edb9519043b15945e48c87cda802ab2e9d46410aa3ac3b6063956c18f96c69ee54e816aa0720018b3061e418b6062dc1838088472062bd6f5fdd28548c0062c418b3062d01878062d418b6062dc1863062e0183716e1c6f51c5989481f9dff5e85c986f818204754f14763357236b95a807a6199969e5928cac1063859254ca816f84ea0ee4725290b247964a952a043fb61e010ba4744a67f54a4865a32b040062ac18ad061c418ae061c818af062c018b1062c8183116872262a0a40631b763046b6f50646f36f45b81b86a321bf129dbad9bc18bc1fb27aa594241781bd6e0198cdc7ec3faa6201605a5784eb3fa9942410ba644e96d36dfa9ac1b7ca53a0436dcca010018a6061a818a7061ac18a8062a86d15ec6c11913061b95e86c430dcb7480480b50e3067062d1d0018a20629018a5061a418a60629c18a8062a4182813f115d46b9189d2e4ca817ed062c83e06b9fc0cb9b2eb2fd3b5661133db9e53b0400628418650628818a306294cec2f851bb728c24106198720b9df99d2e94a81240061f0187e06188187f0628018a1062884e46b0a1a86216e62c1866062b4c3380bd965a53b046df28c84241fdca309056c7b7294e41965a32b065968c2c11287be1be314868c2c132df294a81001873061d41839061d81877061e0187913032035fbc68d617f6bd32300ca982044c8183c3530fdc98807fb294241dcaf53b0569cc86942c1965a50b06df28ca810fe1b4db7ec6b0436dc8601001869061ac186c060c0186d061b8186f7fb7ef12666e6e01755ee4290625e841dfc5d800c840c1061e46e19c394c842417e35fc1b86252cda85f95cc40ad0f957fdc6e53b07b7194241218a5ad8006190182b061a0186a7f61215e94244d8bda99de89aee9f14ec10625b90da73280418a9f6e5a8117f078ec6f53b07fb19424100c963305889abc00609018610618fb2594241c96e53b057fdab00060e81821060f818607ec43607a0794a33fa4d6e457704f22529003fb2d0153a5af2740706605f913952e3fe06936eec3210906e9bb0ec14f1001836060e1ff4183a060f1fa0183d0f34333d6d51fd8ec1d52f5db14b12813b54dc463d5f606f52b3fb07036b0623ff0715f506300ba933049c3ae7f0ec10018337fa060dc18397e50f00b642f46a4694305b83f367576900ecb95053a94a05b91239485c0346d382e98ca0130e740060c81834060d9f8818370ed7201a054472246770534e42f5fba75b93b069ee4ca81371180
  | 11 => 0x15fb72842413773e9965a10b057ac193d6b667c3e50aa629532a10b04a8029829c0064a8192c064b418f1064bc1931062c079ddfc4fd3a81e41876237061e4eb841bc66243eedc643906e1f192c1001927064a418ed064a818ee064b0192e062b45b5df04f01873063cddc018766a43a30b6063c7b6e94e410b63c18fd4800649419260649c1928063b0192b062ac789df14f9ca06a08c5aa957a853f72c1ae302e5d0a01064d58b89d021b606716a0c00648c19260649c192863b17d17f1b22ea0019220649018e80649418e9064981927064a06fdd943fb6de0176a62e22d4e16b274ba93a05d808b5aa99c06941b06ecb9d8fc6e9db5cf8b91d2e94e813af0ae063a41804d7b6e942410ae738dcafe5b04aa85ca4c6942c107d72b931a040063e818fc0638018fd0638418ff0648019211b74bb3b60074212044e08959f92e5d8c18e576213a2352263ae46107f6310a80638c6ac2a41f028bf728c641edb9539042b65968c6c1542a31b05ce0ae6df295281951a30b05472b951a040063c418f3062dc18f4062e018f70628c18f8061dc6b97f9b1418ee1fd6764b16a27330609c18bd4ed4b21313f31fe53e0f06676f90f14b4060c1da16814a9bd0fd94adbe03d0fdc4a14b08b53ac8bd8cba74390436e9ca0152b3f63fa0f0fec3109040063b418ee063bc18b3063c018b4063c418f2063cc187f063d01873063f97e971f967e2ddc01823060e5dc99dd98c183c4ca00ec955043ccacdd85ab1d8c5ec03725d016f50dcb9cad8ec2c76e7f96c113f0018ed063bf6ffb1e81dbfc97a071d394ec1c96fe5b044e800639018e6062ac18e8063a81876063ac186a42b4a46750fb7fa060c02cd9b9bada9018330ac3327362ff7a22ab2aa0018e30639018e5062a418e6062a818e7063a018e9061d418ea061a468059818f42335f00e83418e01ef6684a3674063bdfe4182f062bcca07c19b54c0388183262d6eb6690e32771c3738060898d8183367b735061cd9c05a7f14c82412a81672fd6e966e599c400638418e20638c18a70639018a80639418e7061cc186717e7381641ed6664a16725ee0e62dd91fdc7b99add993e9b91ba474fb6e80e4115c5c90a95c858c4598aa03ddbfdbddbec372dca016fd3e700ba722040062f818e31dca05b41d05905980062f418bf0638018e10638c186f0639018637ad5b0062cc3c818ee6ff7342b700ca96405bac2a5d0a011205fd0da742804032e9dc11f71612a06f71686fcdbec97a040062dc18b9061f418ba061f818bb062f41869062f8183d1745e40bc1e363c47766819be5fb418237a9
  | 12 => 0x1066d8197a066dc19b8066e41965066e819392706f84e2060a9989cc97b019a87b67f57b9063a538d98419a37ba1b35071b6241b0196273d6c1bb71fa5ac1da7e96b054cae46c17ba0f774cb53a05efb72fa56c166f7b60019ad066c01974066c8193f06f41fc1fddfbc18e348036e9d017b472e0019ab066b019ad066b81972066bc19b1064f4193106d7eb56c6fb4254f27ed063848c03dc1b81adeb9c84dc9ba98ca546c17b27b70e17e87e036e72c1ff00a632205dfdfff72794ec10dba328053c1ed93c7b2e996410dba428043fb2de017bc1ba631950b06e8f146c142a310a0400668019a30659c19a4064c82065c1f8818b6601b5bc1fd8894180d9dea1700197f0668419a20668c19a40669419310669818432dd0a017e17e87e07a466800c976707b72dda410f6db7e96b041a0325d0a0126100e96550403a594c17ee4403a995c17a52311be974a53b05eff6faa5e8100ca961045b7dca6a047a2a5bf96c1076dcfa97a04fd9dec0065d92a74e53b07faa59641a96e53b0773fa9e8174c963a05dd40065a8196c064c4196e065bc1971063c1ea02062d876ba778062e4bd88946c4891eccf980065a4196d065b8196f421e9532190418f73fddbae95b07b6e442417af06800ba9130418ef00196406594192a0659c192b065a01969065aa1da54ec16b37a300cb87507b72e564176f1e6107f08a02886a0ca0bb07edea8189eb8bbc18c192b57b0643aa1f9065963a51b046d4bb43841941980064fc19600658419620649819630659019650659818e51fc26b6e46f00ae0df8818ab064ad5dd18c7a018ae575462065c1ec9ba5bd03e5c7b11237b42eb6ff7b62ed1ee74ba87c7b6e542410a76ae7a100193d064f8193f0658019240658419620658c19640638c7e81b4c2696e20ac7e0062a431e6062b018f21ef0fecb88059d06d85f46e069d4065b4c8debd565ecc7ac0064ec193c064f41921064f81922064fc19600658418ed0658818e11899dbb02a9ef9e95df418a70a6c96ea5b045e81bc78c7062a5eb4196b3211615dec1b907d1ebdec47a5ecdda1da41c080feca7804681d8c57a23be0e91b10648c6c1d74ca63a046b43f9ea5de3a98c864177a0b1001936064e018fc063f4193a064ec193c063a0193d062f0d17c1686bb6e70a57a077806289eb5dfc394032a6001edba7690418a36b147c7a400ca87505bcc19647a66bd7a97ac2fa1bb1b80e96a3776001932064d018f8064d418f9064d81937064e01939062e07bc6d41888f9add3c9b8c285df0187e248fdea4e57c7a56ea6711f63bd17d6f266a1e417807e0e877a77b72a965a51b05c7a10e00fca988047c018fa0e0fca651907fb294641
  | 13 => 0x50e80068e81a3d3e2fe9650907b7254241110dc0068d819fb068e0df1fe15e418a5578e96f53b05dd772bfa6c1001a31068cc1a34068d41a36068dc1a38dbae96b04187a060a02d8029944c173b062886adfcadf254e811e8fdc950904298ee019aab7c932a04dd078c0068ac1a2f066f419b3061b43943e03916060e40068a819f0068b419f1068b81a2f066f019b067a067e818e66e806284186c067a5ba83dc31018734cc2715419b4060e019b20e30e4001a29067bc1a2c067c01a2e066ec19af2e65380776e7062804064fd4e5ba419f9063948a419e83373aa628127aa590e41061c00068981a28067b01a29067b41a2a068ac1a2c066e019ac2e30e8535074065c4187d064f1bc14d9d2e58a81225206061b819ed4ba061cea59486414bc067b9cb1dd039022eb2bf0e72be12646d2bc1282bb2797341a50668469000688c1a25067a81a27068a01a2a066a4b80394182a7e36766e16aa6ed23c6e323d47f6caf52a72e7a96c1ec9fa5b043980068801a24066cbb6ea46412660618419a90ec1217620b9060b42e00067f81a20067901a21067941a220688c19b00689419a42bb0e072b72945af018606a5064d1ba0183e76e6be774159c42f918c406099e81d84182c773ecba959041d03897f3fb2a5641060c87e07fdae08d562360019fb067f419e2067fc1a222b80bd3e27b16a21307724c18222352340019fa067f019e0067f419e1067fc19ac0688419a066a0cb96380419e9062d5c981870060edffc192fedcba990419019b7064c5db8406766e9fa5ac10640cba74804ed41824066b80067d419f6067dc19bc067e419a7067f0197be963219042c9fe8192a06580cfc19630c873280659394ec1062c099eea7f96c1128dcfba8a071f6e5a81700067b819f0066d019f1066d419f2067cc19f40668019f5065d0aac2c01961778061e029c19fd6fb00b874705cc98d8182f7f30648c1d4372770e00a764005edc7a1db9fd147c19bc3d73e77566fc45ebd27286e80d04dbe09b50e92e40067ac19ed066c419ef067c019f1067c819712a80ad7306a906189be19c9ad5aadfeb69ba56c129aad0a87987b488c8935fb25a81ec9321905abb5fb29a81101971ecba91907fb2a46410aa0019e4067a42983990b72eba56c16adecaf95b0429c00678419e30679019a80679419e60679c1973067a09f96ec1a5f9c18f742e1fa5ac17e82094c19b087cba6a05e88aedcb92906996e46c138ee1ba61f2d4e816ec42aa62b91b052a213698a8123b0019b9066f019a0066f4196b065e05063bc18f218de019a7065f01963065840066e019bb065fc196a742b91b04fa818ededcb9190419a6065d40321d081063b83f71d20106688dcc0066cc19b5
  | 14 => 0x4006aa41aab069c01aad06ab81a3b06ac01a2f36616b227063dc0190c801063fc18f2063a9cbc19be7722ae062c0182a061cc18b7063a5ce02d4aaca932dfa5ac12e000a6435045acb8018fa0698c380388006a941aa7069ac1aa8069b01aa906aa81aab06ab01a2b1676c1f090a00f3063bc197776f063b418ee069b5be0187d114e818f37b153d069bc7a965109047f191c889d8c7f94f5e7a13f9061ec5e6dd7286c1177001aa206a901a6806a941aa606a9c1aa8068a14dddd5bd418ec53a0cf063d54edef8186523c087e972200751fe1fc307ec0069a01aa506a9c4d47e018f206194006a801a6606a8c1aa506a9baa594641772063a47dd4fea6519047f07e01c47e80069f41a7f06a801aa106a881aa313f4df89b983ac18e67a76e7085063c13f5ef14bd5c80069f81a7f06a801aa213e3e77a8a96321905ee837258e0156f001a79069ec1a3f069801a7d069f81a7f067fc4edef81c0f7370740608c18e37a30638418e206985ce4d886101dc4f0cd1090ccc24f50d4ac7ccd01ea0183b280068f41a3e069ec19f3231060ec18e826712b0c7bc0069d81a3c069e41a3d069e81a7b069f019fc1380608018e052f4f17b24e4060e418a3067c88c0189084a060e87c018e7266ea6f53b044a47b40069d01a77069e41a7a1360a8062f9cf9ccc3e4913400cb744044993b8032e1001dcbfeab041fc3f721201563001a36067d5e8deacc99cc8c9c0069b81a7332b4e95274bc2ee53b2ef001a6f069c01a34069c41a73227067a8fe0398ed41831224062f81884847af72faa6c1001a6b069b41a6e068c81a6f069c01a71067f41a72067c44b4ac8ac41881b7b6ea4241063842e018818b4062b019a07344af067d11981804dc1cc7a1ca4cc5e90c72d73e7a676773f061dca6c3c0186208182d0679819bd4674c799d78fd419e73b27c8840069ac1a6c069b41a6f069c018bc067cd946a42c147b066d0193a7a707d0db7548054f05edc910906dd7246c1060e8183c064bc78581e00fedcae95b0400699596a44281067c553b71be001a610698c1a640699c19f3069a048c3a7a54c8241064c9d80186e060b880608c18b377f0c453514f19e8818331c1836060dc0068fc1a61069881a630699419f10699819e51212f70f9062d82b418a1064c5cfc3e04b0182d77c061b5ccddedcf1cd0186c3c70608818b277efe9651907a594424153200fec9504b0feca8805df4182eeca7519041830060c40068e41a3c068801a3d068fc19eb066d53b90d8187bdc9f53b050c90d827fc1418a9066d46107
  | 15 => 0x418660f60f71686f00649cbd0bb4ca9eb4cac4ac006bc01af206ad81ab706bd01af506bd81aa206bdc1a763ad1b21787fd7ae0659d4c0193277706899ee86a418f57b0061c818660e3062ec1931063f83f419210f46ef0f61b5064983d4bccbb0ca5eb0ca84a8006bbc1ab506bc81ab606bcc1af506a841a7506adc2065981a25177063dc6a08063f419201af0f6001aee06bc01ab406bc41ab506bc81af306bd01aa006bd41a743ab12f06ad818330659418f406891fe04f418f63b70c71ae139063f418ff13f063f01a61532951b04699ff418b05c4905804bc4c84cd4ec4d16e8db8006bb01ab206acc1af006af1fe44d01afb0f3065e0006bac1aee06ac81a7d069c41962a74b93b04192c06883b72e4e410f306ae41a2206aa0006ba01aea06bac1aaf06bb01aed06bb81a7a069b8e9418b3060b57081932064a819fe7f20c4e03c819333b12a7068841aa706ae06a04cc8d84e41a3b1a17f8062ac4ec4b8182412d7e45360ff5b512f369001ae706ab81aeb06bb41a7916f5819fd1a00cba848042065c83b4006b941ae806ab01ae906bac1a771a716d1a50649df945f88cc584a732a0550629cee41a60502c82bc1935062a0006b8c1aa906b981aaa06b9c1ae806ba41a75069a4e8069418225f20bb7c193a0649419f97e35f37f02e33c400eb962045a82945ed6b53f4d063c019a0062b54c03c01864063a41ab2063a88b922303b70ca7328052001ae006b881aa606b901ae506b981a7206b9c1a6637d1a27ff064ddfb4182513430192a06489d9dea9fa8ea44c09fc400dcba104e0618418344ff23d5ddf818aa063b59069f418ee068c81aee1a4069b9dbdfbde84b881a694f22f873a06288be43f93803dc3e52fffb244241001abd06afc1aa306b801aa406b841ae2069bc1ae406a943f81927063fc18e3067cc4b018e51910e84819280e700b65130419f5edcb519041a7a06aac4983fc4b01ab1a7cb53a0772ba5ac17fb001ab806aec1a7f06af01abe069a81a3e7f77fd08192f067b818e706aa03e818e01230fc001ab706ae81a7e06aec1a69068f41a760ff064b819ed067c01ae6eba95190418e4001ab506adc1a7b06ae01a7c06ae41aba06aec1abc7e27fa062edefc24200bd06a95a943883d84903f41ae4065842f0006ad01ab6069e81ab7069ec1ab806ae81a6606aec1a3a1767e07e17be064ac18f6067a819a67b44f93ff7b533b72e42410fe00dcba3045b81a6f069b03d9eb818e17af0bd427141f41db72ffa6c1062a0e988edca76904329d5201001aae06ac01ab106ac81a6006ad5eeb72fa5ac1063bc197f0cb6548043f1946e42c12a00628a9d6e46c1
  | 16 => 0x43c44060e019282f06ae7e10bf631b90b05f88ae9abd4e0efe9310904006ea01ba906ea81bad069e0ded6e0196914c86e42c12372fa4ec129e8c196f06398dda9f2cca816e637b001ba406ea418b8069d0196d3773743756e537a001ba106e901b6806ccc1b706aa066981ab706ae96a81b60001ba006e8c1b6706e901ba606cc81ba766c7ef06ad9bc82ec19a806eb8193f0f4dc8e96b07fa4c86410f306cf402d94d4106db46fc2d47a0dfd8cae46c1776060db69ba4ec1001b7a06dec1b7d06d841b7e06e801b2c3c4fc19fd06ac06cc1a599908c606da832e5d20106ce01b6e00c8744041ab1742931b041b660c84218041935001b7706de01b7906dec1b2706df03a438c2b5288aedc930905dc01b600e93601ad0096303040258c4c1653b90b041a78064c02063c0ae1ea429deaca8d484006dc01b2206cac18a610193b064ccd8c85d8c2813670019710618d09d8c6816a2001b6c06db81b6f06dcd0a48b8e85fcc19791a43a53a6001b6b06db41b6e06dc01b7206bc50a08b419e206b06df1fc8183527c065ede989f5a8d7065230413a199dba823a01a3065e0e94e90006cc01b6e06dc002594941061d8029d08c15c1d468594a4c6c1373061f6e930cac1ba5c32b06e9b0cac16fa0dba4180429484201652930b058864c2c141a520a05d2988681087410804006cf01b3e06cfc1b6206d8c7f9faddd41960064fc18bb1d9d01b6d87ec96a0419684b61dbf3b7254e41cba521904300a5320046c8d1b425a881a7e1c006cdc1b3d06ba41b3e1f90790a65428059b81978060d90ac36e95201062df2e94c2416b3cba531904995daffb24c6417ff724c24163676b069dc991db6eb255281ba5c31b059464c2c11aa42a510a04006cc98a50a94c28196531090594e442c11a906cba3c91b04006ca41b2d06cb81b38ecba539072eba5ac106bc5887a594c641e96530905cf018a272a531a05ce9cf0006c841b2306b9c1b2606acc1b283be1e3063e4c90bf58f41b3276a060b81c1dc1ea019f37eb2755ef06490ce90858f80372d98176a33a06be04e0b13a24797b2ea4e41ecb6539059c018345ed6f55e0d8fec6a0763f2da81c65e93b072ebfa6c1fe9320904006be01afc06aa81aff669538767feca939059a4182d6ee13066a674001af606be81aa81b82f1eca653905985fd42ec03b24d41320001af306bd41ab906ae81af706be01af906a941afa069e4ec06d4183806f7b1065a988911610eb064f4193577a068a5ef5ff418207b36237ff4b706598bcc5062061d49c5ec85a018be26f064883101a661c187d065f41b2206d062d8025440c17b31b7060b9ed0bd4bb9e901a7c32b06abc9b4cb01ab013112a12c5337b8001af106bcc1ab706ae01af506bd81aa306be01a773ae1b30e47fe7af065a02531064ec19337780689deec18f67b106b061cc18671b6062f01932063fc1922
  | 17 => 0x1062a4dd94890ec18f706fe818e2070cd0069c13f10f05f41a6b074fdba93907f6ea464123a06ef5dc819366337f70a373512684b632a0448f6dba4ec112773b001bfd06ffc1be3070841c220708c1baf07090afc193f06f9c18660b2304ac1a67068fc18fd069ac8c8d941c2e2c197f069981ae77f97be071065801a7306ee052a3507b878c19f5fec953905da08d43ac19bb65a932a042a82b81b630af068a019be0eb06d902a6df254a810ac3b1001bf906fec1bfd06ff81bff06eac1c202bb643d9b943dc1adfd41a6306bac18f91be0fdb7480489419e61be067a4493b29d4e41067bdbbc18418b1066e9a73a73c73bca7e32b07727f8ec1fe3210904006fcc1ba52b50a9068d419be065d4006fc81bf406ee01bf506ee41bf706e901bf92b406ee881200618419f806ca018f2067dcef81981c23067e84a81be223e06ec41b2b069e41be1edca93904cd81be762fc7dba6a04b23d06ff96bfaa194e41230dcfea8a0403aa5801fea653904006fac1bed06fb81bb206fbc1bf006df41bf24a82ad79be83e4183a068b41b2106edc18eb1b16fb06ff1cf419f33eb06fe53104fc1b729fa5ac113f06ea41b81bba22c13823512207a06f0623ec06f81f904c8f064b1cdc1ac2061065a4187906089bbc18240636f157a070064001bed063fdfa01bc1b0006fa01bea06ebc1bec06fb81b7a06fbcaa849c395ad1f907060dc1afe06ae818e86b31f506e9c1bbd07106af5ce8193e063a588c1a6f6b706fd9b83236e5a81c8dba6a041c403f6e54162306690187f06eeff64c8641ca6d93b04006f881be506ea41be606fa01b7406fa41b6806ec8486597a4ec10be6ad0bf068e1ef488c1a2306bddab07b818e2067a57f03e465ff13206edd1c8187b0c70ca742804bc83dc006f841be306f99ef81ab1066a84c4ec5adc19a2e93210905c84ec4329c8601001bbc06e8c1b6e27e062f01a634b106dec4b01bac001bbb06ef41bbe06e881b6d06f889f4193a061a9fd01bb006e9c18bb7f36e006eadfd7a58c424112a6e14af46b001bb906eec1bbd06efc1b6b06f804d46067ec1ba506fa86ab6e994e41edba63904a91ecc2d07902d5bbdab832e9ca011e10cba54805ed0ac019340b47ed7ef001bb406ed81b7a06edc1bba06eec7d8032e990112f06dec1b720fc87480449c1be353b6d94e4167dc8fdb6a076ebfa6c1001bae06ec01b7406ec41b7506ecc1bb406d801bb546b06dd818daf42f1ff41ae41736be06efd9e8eb83edba939045f9bfc7bc1bbb06db0f001bac06eb81b7206ebc1b7306ec01bb206cf81bb3062e4185fec19ee06b881b78171062b43f2ea201066cd9dd7a07ec3fd21202cf6fd301bb9008742604c06da41b7a1ec0e21f50f83ac2663d94ee46c1641b7f7a3
  | 18 => 0x5ae41ac1b1fc81c2f4b9062b0ff45067cd0ac33f2066dd5066ab6eba4ec10b6001c74071d41c764273ffdcae93b05fdc2d01bb9077001c737b3122721a90b043f4ec43f0ec2dd724ec1001c6d071bc1c33071c01c34071c81c73071d0cbdc881abb3f7062d85ec306adc1b3f070e41937070dc1bb5071f8bcd4d1b80182ea9653090489818a4060c019eb3bd068b1bf8dd84cc33ea0734235b47af3f730fd00071ac1c6d070c41c6e070c81c6f071c01c71071c8cb418b412007a179201ab506cf41c37064d41c7c064a94c8182c1690ab7370620610628c2b88e88c01c61060bc19ea6ab33006ad1c81a3e30a03e50c8953fcfd4ef01bb3068adbf5af8dd44c9d2e54a813e80714215b27ad3f528fc80071a41c6b071b01c30071b41c6e071c0cad48908818b906cec19337088d4c32e7a8ec187b932a04f9cf9477aa0d8721804ff41a7323b3fbdc9fa3b05ae40071901c66070a81c67070ac1c68071a41c6a071acc9868c3e41cc5c81c81aae06cd81c30064b81c750648d4ac18601611627306c9c5cbc8cc8a5a6a4329070e81aad4c73bc0bb0689c1e4187e5bf3be4ba59486411fd35cec1ab606d883610820136d06d881937393edf8edd728ec11643bf77e74ba32a05d2d8ca81445001c3e071801c24070941c63071901c6532006d16c06c0619c1928071bc18fd3419720603b618b865ba3b0612e8ca8106fe81833fea320904d77813eb65ea3b05eed1a54e80070e41c3d06faf2e8c8641113ad3b81968001c37070e41c3c070f41c3e0042104041c2206aa5cecd841f7b6e8c6410e9876ba3b040070cc1c3506fe41c3606fe81c38070e41c3a2f5066c818e2068d81c282bb0e8062161061069f41bff063f41a60068e9ed0f0719018f24fa060bdfd04c1bfca33d0fa7381f8222241e8be18f01c291366e8ea9653905dbcea819ceb01a75b7c954a04dc8d81cad8c681db6ea3b07fa8c424133972ba31a057c7b6e8c24133a001c2e070c4bb4ae0dc05cc7e9bdc0070a81c2c06fc01c2d06fc41c2f070c01bbc070c4bb01bf40bf644e01b6006fd81a78070ed8065901a737eb381f87848066a418b90618c1a2d068dc18ef0f1147ec1a22776653a90b043e7f724c6410618150a4c2c10618445b7774001c26070a01c2c06ee01c2d2e82ae1236f2124060881bf206499cac7afa5508641060f41b07ae9f255281060f84c1dc419fc72b06e001c23070941be90709c1c28070a41c2a2e50b8484c41bed081c34441a717ff069b01dc193923c76f067ec1b47d01822230001c22070901be8070981c2706ed01c2906ea12fcb9018e706be41aec731063802dd113006fb01871
  | 19 => 0x1437060ec29c99c1af9065965a93b041f819b6427067374ec9fa3b04032e4cc142d42b2a206d4647f0001cac072b81c73072c41cb2070f81cb336e0690c18fc382ec6e8806bd81aee06df8197633206bd5bc41a2e0ba072f4196b57326627d0782ae062a028c1aa4079553c49ec2069bdafd0067bd0a80072ac1cad072b81c72072bc1cb0070f41cb2070c55a0db419e70ba1b93418418b406f8419750b9072f0196a57227c0770ff2ad0a206794193d06f069a81c68564062884b82b42b9fa06b1be81ca3060b06c4ffd6adff86bdff00072a81cac071c01cad071c41cae072bc1cb0072c559cdb01aaf06be019c18fa306e06062cc1af406df01974066dc1c74330072ec1969076563264062981e5d9c1dc1b84230422062841a6d071a01bc2b01c01f1f9c6adbe41ca2060af197a8ec13fd5a97fc1adecbfa9b0400729c1ca9071b41cab072b01cad072b850760628ddfc1d01b793ff22d875ba3b041981c647744240609c19c1a1bd41b1f8c1e00072941ca7071ac1ca8072a81cab070dc1cac070acd9c1a24064d018be06aa076c1afc0b41b306bbc1ae7071c4196f06098cac1a270b3072d8196456c06ba01afb276062841f01afd53eb74ca3b05bccf95f84406bb6a594c64107261ea0fec18bba963109041d418bc073074001ca10728c1ca4070cc1ca83630b01af13753206b8c1c6d0688c1cb22a3238071dcf8ca0797a6062e58c6a42c1062e81c480a3001c7f072841ca20728c1ca4072941c3107298d854cc63151340ae1ad06ba41b71071ac19691f93250ad072c0193e566364239270061ec18600762640a4069dc47fd06ba10a1afc3cca853901c3a088069881c790ceb01ae2001c7e071941ca2070c018c1bb43019b8121068f40071f41ca007288cfddd44c41ae70659d012c322564076001c7c071f81c63072801ca2070b81ca37313a7530071a25528cac152e06b066ac1abe53106bb819af068f80071e81c7c071841c7e071fc1ca0070b0cf0ce4fe0eed4b82a46a02a01abc064e55847067f01cab0711019bd3bc060ec18b406e06f20206b8dcbc188e953cd8f8e90ea0ea40071ec1c7d072802a069c29c1c656b9072a83b49ec9a01bd8a43f01c6f0f3066bd94ea46c177d0649c0071dc1c7a070f81c7b071f01c2987b962a0418220a51a40a47bb72e8e410c1abe063943a5ae81b7c2640f8001c74071d81c77070ec1c78071e41c7a070981c7b3360639028c688288a201abe06ad81b6607180193e067d81ca52652fa06af4193353b061c01a6c22e0e822b
  | 20 => 0x1074d41d36073881d37063c420a0071981cfc25dac1cc18f606de41c6f060001d2f074c81cf6074cc1d34074d41ce1074d97b02063c01fc1c65066a01c9506de16073f93ecd071a099ce4c1cff0605019d28c0074b81d31074c81d33074d01ce0074d57ac2801f84065f41b7706ff820749818a0337074b05c41c33071bc1925182f14c019275314a2001d2d074bc1d30073d01d32074cc1cbf074d002a4c881070cc1f8206ff01c62073e01b750749018aa062b8cd41d23073f81c6507198f36e26452e001d2b074b41d2e073c81d30074c41cbd074c81f41bfb071841cf706dd018a9334081c32062b41d22073f41c64072b81c6552d073ec98c0074a81d2d074b81d2f074c01cbc074c41d2816d068c41c2f065e45a8187c52c074e0db01cad1ac07383aebe4ec10718c18b4062d40074a01d2a074ac1cef074b01d2d074b81cba074bc54418e9078065dc1c3e071d01cf4061e81e9cb419a106fe1d8c1d3606dc5d99833136a071f81c670fec878057d403b21941063a818f016922c166b65e93b041cfd1a707406d001d24074941d260749c1ceb074a01d29072d81d2b068ac1d01d30070e8197d06fd019dcfc1b6d76232d4f0385e002ea4d4136523b071b2e8c84241071a94074c04f41a85073e81c773ee9a81b65e32b06ea7f8ec112c001cfe074841ce5074881d23074901cb0074956ec1c3e0cb9628041ced060065d818be070dc19403721c81070c81c2106d9402d94cc146f0708bb72d4e412c1aa9549582735480073e41cfb073f01cfd073f81cff072ac1d2000edcb305b06fa018b9062bc1c6406d85cd87ebaea4c2411c1c6d071801c36070fc18af07081972e4a81062bc9dcbfe3b06486cc2c1121062c6ea78cac1001cf2072e41ca406fa01c28eba9539041b2272c2c0073c01cf1073c81cf3073d01cf5072881cf70639c1ba5063e4193f073f01c3c072f21964cac1350070dfb72cc24106499486cc2c1a93b30b0418b01ad38361886012e1b2d4a81001ceb072c01ced073b81c7b073c01a78feb930907fae54e4106edc03ae4d41062fc1cb2068e7acc84241a65b32b0418aa070b01c2d001ce3073941ce8071d41cea865cb3b0418eb064c41c2e072b837219201b865309061928cac1063dc18a3001cbe073801ca4073841ca5073881ce3073901ce5071915ec1ae3773066c42b500688c187f064dc18e706b901bb0072a81ca62b74362730087544041a7b72e82410f1072b17071a828371fa9ac100dc870043f721e0106fcddec19e4062c10b41865069a01fee57a8ec1dcbea3b041f832e55201061f1c9c1cb372a321ba0b0419bc7280cb9328041bfceb9fa3b041bbcdcfeb6a041caa001cb1072cc1c77072d01c78072d81cb70e01bf081ce22ba06be8280aa89981c70072840072c01cb2071d81c77072d01cb5072d81cb73720648120661650bf1be30506be81ba2065e8cd82f81ce175c90196f57726a
  | 21 => 0x137d4fc06cab6dba96c163e075841b300688c1baa1694794f7b64ea3b051d81b3100cba1305fe81828532ba1b041821063ccdfc19f0075c372fa96c10e764cb53a043b41cfe001d7d075fc1d63076801d64076881da3074bc1da443f064f8e0ed0c1d69067b41c6d06f981aaa063ec183206fac24780759dfb81d7406bc12a5fb58d80075f01d7e075881d7f0758c1da0076841da2074b81da3074898e50f819783419f506fc41bea16b0ee322066941cb2073a019ec06e901d664f4065813b58c05958d45a45801d2a7eb074e8197306a9c18fd1624a4075e53c04dc1aa3063bc4d84d40075ec1d7c075f41d62076801da1074b41da263843d064f0c0c3ac1da7072c41ce70699419eb06e8c193f071ac67e0066d81969064f819f5075e13b819651ef27d064c55f91801ce44ef2a50738c2b41972d8eca6a0462a5001d79075ec1d60075f81d7f074ac1da043b0e9064e8a1019e8072bc1ce5075941a63071a41ba1063dc19b4064f019f3072e01cbf064b418eb063ec1963065c01d70066fc6267474274061f80324c4c106143d4abba5ec3b040075d81d3d075e81d7b074a01d7d073f18cd0e01c2a070ac19ef071987067941cac06981b070b018e863d06df81d2606a84196d066c419f010316f7b706e8f63b25a814e9001d74075d81d3b075e41d26075ed8c419ed071905072a81d60063c418f206df018f5063cd3a01d6b0639c1d6e3af001d73074e81d77075e01d25075e98c11ec1d70101c28063a819e2072a46d81b7b0639418f0065a818f44e712e0639b2eba4ec1ecba9090418fd063f00075c01d71075cc1d74075d41d22073d803b72d41082fc1a7a072d02c81c2506ee01c24001d6e075c01d71075cc1d20075d5f0be065dc1cba075ac1c3e0b16401d90981063ac1bb6069f4dd974d108197956f065916001d6c075b41d6e075bc1d33075c41d72073f81d73629064b419e506f841d42bd72a4075e261ee5ac1072dc1d3707106ed0e074ec1cb73ae628106f072912f81c7106be419611a6194c641ba931090402e4c4c1061b019ad98642190429850a5060200075941d660759c1d6c06fdc193c075c41d3106bca18a4c6c10dc862807b2194e410a186cb54a05b542b31b07fb2cc641001d600758c1d65078141d2a06ac41ca4001d3d074901d61073bc1d645fa06fc4024c85c106fc403b6e8c10ab066a81c71062b41c2b776064c8453dfeb931907b6e4c64106ba01b604ad001d385f5064c54ed2b00074e41d3e074a41d250748c68c1d31001d36074e01d39073f41d3a074ec1d3c073a01d3d063ddf066bc1c26079066941c6c07489cec1b7f77133f00eba9504195dccddc1c743c1c7b131eba931904ef018a607588f1b6071b81f01c3b0fae4c8641074ac1c732392a31b6001d36dcfe96a042806d0d001d30074c81cf7
  | 22 => 0x41ca8068fc1da206acc1da1069b01ab40759c0077c41df3076e01da3077e01d774b31610749c1d3d06bc41d60066d45081b41bf9074c18e0433306dd01c7806dfc1d2b001df0077c81df3076dc1df4077d41df6076881df7075d9ab52c85801b01e0406fd81d26074f01dbc06ae81a697b0078841bf8074fc1a36542910b047ac1d35064d81ab147738ff41d7943e069bdb13642d5634b407b06588af81a73001dee077c01df2077d41d746ab6350b73f2074074e8192a5f17b4077fc1d3d069b9589ed41961061bc0077b41def077c01db4077c41df2077cc1d7f077d01d736aa4af07f07e1c1bf30748c1d3906bb418fc13d069077f81d3c063f41cbd3f65ed0c20f2134074981c7443c664475075b92981801b2e5f0634001dec077b81def076cc1df0077c41d7e077cc1d72076f10b81cbc07d074e01db84ac437077f41d3b06cfd0f41b671e81508c0077ac1ded077b81db2077c01d7d077c81d716a80065422057c01bf1063e44e81bf00748018fa072e81c3f5ea075941c7ce964219054d42c50e01b3c1301e542b420261f699281001de7077a41dea076b81deb077b01d79077b81d6d6a453b0780630c4dc1cfd074cc1be3076cc1df83f02ff4a74320698057a7074d819b606ce90e0b064b81d7706cb4193c1e3060d41d76071c4643a42c06a40182207480180834c84cb53a04d06ae80077941de7077a01dac077a41dea075dc1dec075ada881a3500cb964041db4481b73060063cc4d01a81cfa074c01be0076c0ce41b2a064e478019b4063d01cb400b8745041df4074c81c6ddb6e95b057881c770b03f9071e01cb0075c81d712c19bb7fd073ee992e4ec1eb6f95b07fae442410da64280610ae46c1642b91b0437210a01d8eb64a06132e4e8106ab40076e01dbb076f01dbd076f81d6a076fc1d3e071b41d3a075ac1ca8778eba9109050fee9ba56c1068941a28075ac18fd075801d2c3e487ba53a041d2a075e11bc7074d41a351f00fd0a5124238b64e93b040076cc1db5076d81d7a076dc1db8075941dba074e51d43f81da3071bc1901b623c48c19bc073fc1ab300eb955041de3072881cf107487ad4c86415f82e192d4ec1074ac32190a01203070d87a989bae990e41074bc0076b41daf075d01db1076c81d3f076d01d33075941d7d073e43d41ce7073f01b3b068a41b28101d2d071ed007bdcbfe5b041cb3621ba9e53b040076b01dae076c41d300f90aa073d8ee81cf95ffb64e53b040076a01daa076ac1d6f074e81daf074b819a1072f81cf4073841cf7073881b2306cd800769c1d6e074e4bcbfae54641072f1f840076941da60769c1d6b076a01d6c076a41daa076ac1dac074ad98919c1bee075b43d49076c41cf1075c4183a06fcc19fe06fe81db606abc1cf47f6075bc182106794dfc1825060f40294c8c1060a98f81af732a
  | 23 => 0x400798c1e66079a1c81494206cb5bd43d41977001e620798c1e64078a41e660799c1e69077a06c83983541dae074d01cb71a6079cc1cab87ba95a041db0062f418f9063b818bb078f81b6c001e62079901df20779821b00e44c1e71073a81db3073d41e3d073d81b6b001e3f079801e61079881e260798c1e64079941df1079981de5521068806bd2071941d75076ac1c3b06ca41e70072d018b90688c1dae06e95f06da802590941069f81bb1075f55981e3b065fda941bf35f8073b01dba46d4ad0dc941c6606ff01b2a064076ec1d651f9071ae1f6e9281426071bc1a419c1a00078f01e3d078fc1e236f94fc0f2078b0321c86011a20d6bc3c81bea17b1a32372fd4ec1001e39078801e3d077ac4075bc1db6feb950907aea54241061c80078d81dfd077a01d3d1a3eb9f53b041d6b0ab061c00078dc1e3807799086cb93a04d074e3b72d4241074e6a4ed42c1321b50b04bc61b2cca81165001e2e078bc1e30078c41df5078cc1de0078d41db4064f45f82c910aa0e4075901d7a0728dfb81e3f068941d7d065d4e3c1a6e00d8644041bba063070d41b21065076a0187b281ceb0629cf8029dfc81dbd00b9513053b038dfc0dc81dfc16c174865cb1b07f72c4241532b10b06a56c42c186cb53a058ca542c10d86328040078901e27077ac1e28078a41db6078ac1daa4e6072b81ce9078cd2f58a81a7d0624840b6074e81b24072e418d1dc1cba081db4063dc1d3d072ac1db306d3e106e075d41dae001e260789c58e1b2e568146d473066741a00078841e220788c1e25076cc1e280769c1a70078b41d6d075c01ba7069cc1cab072d80078801e21078881e24078941e270769819f0381a29078b01d6c06eb41d6f864b93b041ba5069c01ca9001dfe077fc1e20077941e220788c1db0078941da46bb4e0481e8b16e0a2074d01d6a077a81c26073b81c73078bc1b28075b41abf06abbb6e996412c1a3d06e801ba7069a9f841b7337606eac187706dc01d3c7e2076ec1ae9643951b0590e542c10743108051e03539ec53209041b7052e070802955b40077e01dfc076a92e8ce81c2e070e81af86ed070c01b7a47452a070a818ff068c86cc8690c281075d01d730709036e886013bfbac932a040077d01df6077e41da6077ec1d7a6b14b60c5901e01c01d60077801abe436069b81e250758c21c1a3a074cc6069841969074e87c01ab6077b81deb4ae432060f42f57dd2e418365684332e307b06ae80077d41dba077e01da5077e81d79281ce3071a01bef075b81ca506da019a7074c81ca906ce41a600768c1ab4076881a6d06ad41d68001df2077d01db9077dc1da4077e41d7808606e162076074a01dbe06fe819e0073881c670788c1939075b41ca442006d9c19a6074c41cb0
  | _ => 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem checked3 : empty (outer (pins true true) blocks3 24 500 24 0 start).last = true :=
  by decide +kernel


theorem noModel {g : Table} (c0 c1 : Bool)
    (hg : ∀ code, Sat (value g) (premise (pins c0 c1) code)) : False := by
  cases c0 <;> cases c1
  · exact refute hg blocks0 12 500 12 checked0
  · exact refute hg blocks1 16 500 16 checked1
  · exact refute hg blocks2 4 500 4 checked2
  · exact refute hg blocks3 24 500 24 checked3
end CC8

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H4]
  intro h packet assumption0 assumption1 assumption2 assumption3 assumption4 assumption5 assumption6 assumption7 assumption8 assumption9 assumption10 assumption11 assumption12
  refine Classical.byContradiction fun hc => ?_
  apply CC8.noModel (h 4 5 6) (h 2 3 4)
  apply CC8.premise_sat (g := h) packet
  · intro row hrow
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v1931 : CC8.value h 1931 = h 7 8 11 := CC8.value_turn h 7 8 11
    have v1385 : CC8.value h 1385 = h 5 6 9 := CC8.value_turn h 5 6 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hrow
    rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · revert assumption0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v1656]
      cases h 6 7 8 <;> decide
    · revert assumption1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v1929]
      cases h 7 8 9 <;> decide
    · revert assumption2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v1383]
      cases h 5 6 7 <;> decide
    · revert assumption3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v2202]
      cases h 8 9 10 <;> decide
    · revert assumption4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, exists_eq_or_imp, v3294, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert assumption5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert assumption6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v1691]
      cases h 6 9 11 <;> decide
    · revert assumption7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, exists_eq_or_imp, v291, v3038]
      cases h 1 2 3 <;> cases h 11 13 14 <;> decide
    · revert assumption8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert assumption9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v1931]
      cases h 7 8 11 <;> decide
    · revert assumption10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, exists_eq_or_imp, v1385, v3038]
      cases h 5 6 9 <;> cases h 11 13 14 <;> decide
    · revert assumption11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v1385]
      cases h 5 6 9 <;> decide
    · revert assumption12
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v1930]
      cases h 7 8 10 <;> decide
    · have hv : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
      simp [CC8.Sat, CC8.Holds, hv]
    · have hv : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
      simp [CC8.Sat, CC8.Holds, hv]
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
