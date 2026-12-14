import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1

-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2: part 2 of the decision list in reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1.R1
-- Credit: @ajghergich
-- Written by the Opus math desk (claude-code, claude-opus-5-5). The CC8 resolution checker below is copied
-- unchanged from the merged proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H4.R1.H1.lean
-- (by fastnormal1); only the pins, the certificate stream and the final theorem are new.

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,false)],[(291,false),(3021,false)],[(291,false)],[(1144,true)],[(3294,true)],[(2221,true)],[(890,false)]]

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

def blk (j : Nat) : Nat :=
  (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x11440bb071b5c874a041bc1f83ae5920106c002e82f03002e01982d81902d000b90cba7680470adfda7309041882ac2c656e9d2810fec958043b2e5601ecbfdab040b9da76a072f69da8129d0ec9648043f2592010c963280658ee82c1101e03fb71601073c5d874a041c000edb958041d4b0730028d695cb64a0592dcca81642ba0b05a07021c7400740fedc68040325940165c874a041bc184a40c4524c032e548195b874a0524d406a95cb74a0555800964218042d9086010c642180401908481066ba741090769d042410dba76804fc9da76a065b21d2810fedc98053b9edc8a043ae59601b9ca76a0580edcb980402e1ccc1873ba0b0772dcc2415e5b2dd2810edb768076dd042410037259601603f25960100c9652043258860100dc98507b27ea2c14b721cc2410fec658071b61d281b6c874a0403b2d901ed87309072e7aa2c1c9fed8a05a96b874a0658ae82c1db8730907fb6e8241c9edb8a04065ca74a065b29d2810edc658043b259601c6da74a0727b6a281eda73090407642109069d0842410986428065729d281b5ca74a043b7256010edcb5807276ea281cb9da8b076e9cc2410cb9658065ae9d2810c96428042590ca01c9da86a06a190c241 0x5949cc2c10ae0029829c2a02a4029cc0c10a90aa06f16d16f10025951810ae0b416d16f00ba762045903c40383f6ea20100dcba10436ea1a0116600cba76043d832dcca01fdb730904206c06d13d0eb002b42afee9cc2410ed23b7eea281784e6dd0842410ed8658044e61b6dd281004f8b066b764209044d0255086010c542180430e60ab0ac0b50e80ad0ae0b3082c448c2c848404449920ef021729d2811320a30edc858043e0a084b02844ad40a30029b1769d2810ae0ab30484d0ea002e84b44dc4b21b29d28186ba74a04029d914165ba74a043b721a010f00ec87480490bd1c1fc32d90a01b6da74a043b6d9601edbfa8b043d836e1da010be003f41c83b6a1a011031851c00b312b0fb070865a74b07b3f6a2810cb8658043fb2e601cbeda8a0400fd0edcb88042c83fb72e01cb8730907b67ea2c10ed96580440ad0e4765a74b069d9082410f107f002a42e594601b9eda8a042994590c281feda309042d659368ec15c2e590a010b54218043a0076543090401d0c0410954318042d50c6010c5431806ea1cc241ca8730907aa1cc241fa87309043b72a201dca7309042ec015084010965218069d948241b7652090419aa59082410064324040190c0c1) (cond (Nat.blt j 3) 0x1865ca3b06196e8ec10ec0604ae721da811f50cb951807276e1a8117ab87da3b040ca74109043c03b87e403b729011a200dca7307fb69ce41000329d8810edc7680771d04241865c74b042f821e60e81e81f1005d9d068c2c10601771e617995c874a043d8f001b82594820155085cc2c1651730b05909cc2c10984218041943b4198365946011681ab96da84a045beea108241ca842090610a8c2c100a8423043e018418ae5b292c10ae16fc87da3b0772e1ce41da32109065b2e1281865a32b0612e8ca810cba8680772e8c241003a83ac3b41983b83bd21c4085986d01a401b1302cc2d50ca010e3001905f83dc3190ca011afa964309046c02bc6bc6b4013713800a7423046904e03d41843b69da010700bbeda4209044a0413d1ab0600fa1730eb13e13f13216016d0ecb768045bffb2e824110606f006984e46904e03ac4dc5a001391a70f616f0fe13a17813c13d004d05b725b692c1160004ec3ec4f03bc49c00a9a765109042a5d9690ac117809865180432594601dca42090448e197292c112a06e13d00a0b20b30b50b60b710029d95410b9a752109042dc018019480410065203042e5942010c96508042c84982c449c5b0a16400290501485cc2c1 0x43849d442786e192e8ec10a900cb86004590023a964ba2b048907e021fd26c1ff17d06f1f4229248a08f0026122c22d26096ba32a048c42dba8c84241078d87ea3b048e403b661410e7edbfa7b045c08da5b6dd281741ba0b040236261262238263264266268348dc9a48e402e9cd4123a06b964a32b047b48e31b6a128107400eda750769facec1ed7410907acc84241b96d74b06a12ccac10fedb9804693b6e9ce4100784325906011e723f00da735061928cac10a0005b85bc5c43a85c85ccb00a7545048943fc89c4807dc4a460b9541804025950413402e59501b9ca75a043a0794017822b23122d17a1029c8906f828c222e13422c13613e16113713f228234008bc1f48c6592e8ec10f70e528022317822212b17a006dc6e08942846e438828c3c84f43cc29c7808b85f85f431ba1bc2c3d0259082011e40a71e5007f479c68c3c86847cc6887c40063005420204255082010b5420804315082010601829add944241516420a041804ec4f04f82dc4fc5801f85ac6dc8948903b06bc1e85d45d021b11f61e017c0eb17a1ec17b1ea007fc6c85f83a84c05fc6ef2df68ec11bb1a60028c0259448112a0a3303b729e0141d968cac1dca320906e8c84241064)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x45942c7e8c84241765ca3b0402e90d41765ba3b0403690d4112b12c3831fd107fa5b6e9281009b05c89b42ac01fa1fb2230b64318043190c601202ac2a872ae2e52b02b22b32e02b51390fec6e874a04ad996e1d2812bae87fa3b043f2d96012f0cb9fe8b04027b2a413327d27e06f2b62a02a10ec00a94294a90ae002ef0b2864da3b0619328ec11bb12f26a1212ba2e5c64da3b072761da810ec6418041ef61fe8ec1c9ed86a07b3f61a8122f002b03f5885cc2c1641730b046947c06983f82619060106600ca735043af28c8424170af0032ea4012bd0edca98040372a0c10e900dca750729f6cec1db3210904323d07e0a00e30ca865804027e2b7269dcba739043b2ea601214199fedb73907fb6cc2412a500dcb7105d06cc2c12a1266008908f7176a12812ab07000036ea0c100dba77041be5aea12812620ed0c3fb6a20106c06606a06800d27b27996cba4a048f6e934cac1cb7ed3b07fb4c8241008d403b72d011a40edba9804617a1ab0692312262a2b96c74b06e9f70ec10b2dc32109042c1d970cac1002a42ac2a8050890897e9d0424100a741305d06882c10ae2231e012c0ededa41090422732291791ba2281a32270bc226009d079b72e88241 0x127237dedbfa3b0403619141321ba0b06136cca81007d3b6bf4ec12b81f67dc868c2c1fedba390612dc8681360cb7d32b06dd34cac133d005b69d34c6c1a74d32b0769c842411eafed31090550721eccbaed3b061f28ca8127eecafd3b0400e007e1230e10eda828043b6a12010eda85804a947c03b68ca0100a842104ca43bc036e8dc13600e132b10de69d30cac1a74dc3b043e400f70f8a84c32b043e069860e0ba7c32b04c96169c86810f3dc7210904031d0941002f03a43a03a950ecfd32109076dc84241ca7ed3b05c0feca88061f2cca81ecbfd3b0400e800dba860439b2e76e2c123d0db8328040372e8c10a82f700b8431042a02c7fb6d0e410a800dcb73040372d0c1765cb4b045c520b92ec2f5c96db4b065b2a128106300dc8710402dd094133613f13d2e61ccd028c03b6cd410a9ed3210905c86cc2c1ca7d32b06129c868100029d09413ae9c84241edb320904e0987218069d36cec187da32a04690a00ba0bfccacc87eea1ce4100ba8750402ea0d4126113aedfba9a044b81a48bcb9e5b69d28196da32a069d2ccac1edafb3b07ecc84241003e80148404113c061a7654390729d95241fa76549069d90424112123223412000fa87505f121122) (cond (Nat.blt j 7) 0x769ff8ec106b00fa0032591013f30c9410804fc06fcc505a86f87ac3ccfa05f551bd4c7bb176e52810cb8748055cb8d32b060868c2c194b821a04000986400402a590c100864270533770fedc8804ebcc8c5e4ddc5d0ffc991084fa433bc24fa05cf61facec11e000eb09ed08c9936938cac1da4ed3b04991a0e5266c87fe3b0721b4cac10fc86580403b43e03be1add87ed3b044dc6ac380ed46aae5b4cac11baedb8739046ebb6e8c241c9fdb8a065ae9ca81dbafe3b041a0f0e2d87e32b0400a940ea8f84eb0eb8f8c03b261413bf1fe683690860100a64270422341c6a02e8dd0efc0648c726368ec132e649832a04f98859082813703e73a63ab3e94cec45ec5f87cc3b4bb8ed4ed196e5b6cca81008b9c2f3edafe3b041e58868c2c16ff8c842413a10b4c87e32b04c98efcf84f8ceac5d6e1f4cac164eb8036e0641e23b00aedba74090433702ea36f22554bb01cd6c87d32b042bc03a63711878078478889438803290d41b87ca3b0438c884af4a94ab403b721011b985cb74a048f8927a3712ce94a30d003b29da011e936932026c1ea36a07d1fefed8739047fd222cfeda43904037290c124036e8cc1c74da3b047e03987f4a92dd368ec10b6236369 (cond (Nat.blt j 8) 0x51dd723a1f616a07b00fda350552d43c70090c013e13f23700ff493030eb87680503b507d1f107600eebfda8a04cda7fc3b04fa7f0c8424113b008bd2b08c07b04e81c4f9cc2656e192812852400eba76804fd2ebb70e81343fae560122ba95c32b07fae8c2411eb338fdca73904793aff722810680eb864806e1b0cac10118429c78019402ad2af2250eb00dba73050ac3accccf9d1e8ad91e05b06b95ca4b050bc2e54860142d95ca32a050ac03728cc114e9c58c3c42f45ac042c3fb3ea3fc3f42e064ba32a06572e12810e52e40ef00eda35043b50b84fc3bc3c43c0fe803eb07642437800fedc4047b4fac7a11cc0361ccc100a8425051cc19d1dc22753ff2312332351e54c02762b922500a3213045e05e48e1d9768ec1224eda210907276dda81c95da4b04fe43fb5da010fed8680619368ac10c9521804ed29d88424100ed73504b12f1403b6e141db7ea3b0448402e1cc41010bc898ab95d32b04c2d20098c8a4fb717619281eda74090769fb4ec143212617d09862180418e572192813a71002ea1d811ff2a142716e1b4cac100e84e8c3f2e56011c32e1920186ba32a061ae9ca81cbafe3b0769f8cac1070032ffb6281cbfda8a0761b8cac1 0x142643000d852fcea14b88b94b08bc8b402f937736952d4bec9dba7a06e9d9524100a9133332723762332361732340e000fa83504d80837342036547152952a2670e152c0bb269ed7fa3b0727b5da814771032e1da014be335db7fa3b041900ecbfd8b045b51d12a800edc83804fbcfdd2d403721d8100c873104ea08ff71fe8ec10fd86580444b91711690908d2d059c295307b07f00a2ff0cb8328042f403e54ea16f23e17186db32a0438802ff07e1a11a23f64274f00eda95804dc468c690b912b069499418d2b80372e9c1261243b7212013e30edc878040372e14100cb842043064432688d898c2ec992172e9281549c4013e84ca72a04ef05bc4d50f00384f071e0134fda7409045bc5c10e89bc694788487ba32a043ae1d201472061069005bc032e8cc13ec170013990e034354374393ecfecba39050e42d90d42dc8ac2c000b1fdba739053a4cc08a42d02b8317d545b0f9a1b28ca812800ee0af27b3f6e28100032a1c41490808902a4823123210980196572e9281150bffb21ce41008fc5d721fb4ec11760ec8648045da1b2cca8117700032e9c8142743e42942800ecba507fb29ce41012e0032e614146a2e04b5b5c864a0451321f70ec1)))) (cond (Nat.blt j 14) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x1963da1b07fb68424100198afedba1905d0ae86c1115921cee86c12fe1b1b6dd2815b14203a00036e1d2015754a35affa8731905909cc6c1015d9488ed14b0000321030400c84141743210905d4c842417632109069cc84241a832109042610ca01096532804261cca01654732b06a1cc424109854280401d0c441654731b049dc01084041004210304015040810954108042d5042010c541080426104201215410a04261082010985108052b45b13d43ecb52a5614e3b5c964a055895acdf95b55bc756c0f11ae5b68ec11bb10ab54ae5ae0ca812ffcb8da3b049c0189f3764705384715371bc1be1a501290d8003b14760f436c3fc2324b92a95272fc1781e11e05364e223a4ec1a9008f48f88fd1fc980db4aa11b949898a5b69ca81263236264238a87b32b04000c97640572e51ff2e400fedb5047fd0ec880884aa13dc888aa4ac888caa8890894898dd890edc818041a90b1f00ca81204032a108184cba3a06132dca8106a00a841104d8bfae9064133f0b42294252a52ac22422622522822700b3a333e4a428036a1d8136a22743452e43632309865080433710ff1b236dda812a80c05334a30eb765b30b05d96ccac12a5232c87db3b0769fecec1 0x10645395ee125098652804763b4645ee3be63907437f6600b3382998d4025909010760a4dc864390425884201862a31b06d7218a81017a41b17a91f54d0562f0addb873190450edb8580616e9d281014876e9cc64116937edba72190595cc428107937d00a872304254842010098724042608420100a82110455ae5e186cb74a055d58b43b219601db86439045880fecb73904e895c4a96572e8a81ba2d31b0404317de477065dca4219076e90864106100da31305d97292c1765ba4b0403b6e94152747242f5b45ad2fca7642190771d08641db74219057c905ac3d6b518085fd5b0cbeda7a0772dcc6414f607e211e9fda8a07b3f69e810fe9658065bb1d281029d90c6410543108049c0adba310904df43b2e1a0136b57253a4eb53c0ec8768061f2e8e81007915b93ad4e001333f216e42fdc873190458cef909cc4281fda310907728c424113822c136012d56fd5c9784000edc92056dd5c044ea18057d5b40c96528055f94d56816d56c8fc45906feda31904029cc4c1742a31b055216c578475e0b5c642a056f96e96f0042222a2d6f56ed6e43b72da014ff57f3b500b5424042d90ca010b5210805949cc6c170d4bc4bd4e55ba3f4426310a061ce842c1) (cond (Nat.blt j 12) 0x448000ba5af1c1e83fc29428428c28800f70760f552a015f46f4bed5f1456d0f6854ba3b059010dcce16af2a150e41a865439057a81d01803e400ed16b311d8bf0ed8b1424f45785a063e618fc04e54b56a90b963280725b68ec1018f46c48c729f68ec13af0e54bcfa74219042bceb0ef1ab044ee4e06a43e263523c2f30ae43f6a14363bf0edb86804f912c97cca818abb2fea2c15f3015bc6bcbb45f12918e400ac0f563c0f4001885895b55d58cf27b7228100c9850058c8b6341a81ab3e800cb85204032e188113f00ca86204356706c57a42446300dba75045941881a029404f10bf781f41f02f42806ea196e92c107e0a04f1dcba31904589f4ad6320a0657320a051f02802859cbf68c82412e04260a30a167c0a55770a60a400780032e5dc1cb742190444eaca74219051d98981d01e92e53e59b59e193ac477dca321904053b3f856c56e13a119d8c66b0e9ca8731907729cc6415ab019c4fc5f3f2076742c31b04182ebb71e81fdc3109043faea201e9fdc8a07aff71e8107696eb74a040ca86439072e190e415a00eb865804784eb07881ac6fae571d2c1000372a181060da765490769d0864146f3b600dca770418c3b6a0601537568631065 (cond (Nat.blt j 13) 0x5cc8047e07272f72e731b76421904ba00086432805cd97d1b8031ff1c03795fa742b31b051e4501691417207c425220a3dba1a0402e8c4c1133729fedb31905c949a95900372ccc14f236e9e81517f04dd559cb87c8d6290b6c6c100ba10307fb6c4241010bd3b81f8ab729b68ec100dba3604032e8d811c03b6a1016f65783aa743b25da016f34211f312787dba3a04180fd9be7ee8c86411ef257c44b0a96eda4a05c8803cd572ba7421904fc9995be8489be03b725a010edc97805bcc8e07abee9086415ebedfba7a07a7eea281864cb3b061972cec11226f91bd96ed74a05d96842c1742da1b0458006eb12d6e06ed6e26ef6e43e62958cfa45a17ddbd25936cec1012f0f4e841bccfbd95368ec10e267a184e02cc32994a010ed652805eba65439054dfb7ee9a813bf02ea1cc641fba73190568169990ed87680569e1cf686c1864db3b044c9af44c14840439582e550a014af0954328052e8025509014ae6e43e0b765439042cdc3d9c59c8d1d29ccb54d58c1952e8ec10cb6328048127162133096cc4b56d04bd6d40b64da3b056bc4993e2d8f686c11261280060d6cd4bc52cac81f96e448d6e03c7f69cc6415ab5b50139c3e08e98a03e56a032d94a01 0x4488691cf45d451fa0031f2685c5c73c4af1b51bf7a81e0187853994f4d996e55916e9b3a8732cbfea8a04de0067d6a973a27517257556beda731905622317e1f6c95d74b05e905c7b68c42410626f6ea86439045c45cb17618a81ed86439054f43fb65601115a9dcee575d2c1b86d74b04db9a88dd40db9ea8b0559c036e54816ec01e917c9d8c75fdc96d74b07b690864120035d094100a7421054e80369c88101cd989dd8803b61d4152eed8731907b5d0864116953953b53c7791baea7421907fa8c424100ea8750727faa28103aea1ce414670aaba87219043faea6010741f61e616476816516ea190e41a86b74b056fc190c420175cfc852b00036a188176f3215f71aa13c1b40c5210807176a0a81c5d872a06a0acc6c1368feb31090400a24e50fdba9804ff938cffd8ed0852a1bdd2a402dd0c414b142242342442574036e8c81155c539c6880329d9811a21a31b765da74a04273917b73b76273d438434665437001f81fc4c86a048c1c81cc2c01d16a81d50cc063771cc41e1d72f1d4a81f54d81f9d842bc4c44897f869e1cecc6c1873b71b061cf6c6c13d407700b710305cc9909c42c10096331ff0fc5f80bf1d88450ff6cc82412c88872ea6ba))) (cond (Nat.blt j 16) (cond (Nat.blt j 15) 0x40549873a04fbc032e55817a530a7f52790c964380418200e606084183a5fa06a297f0ae4f6aa062d84ea3b050c6db84a07b6e84241843ba1b0610ae86c1526431a0717610a810e9009b1ab69d0c8641060cc0649873a05d90c86410c5432804150c82017a1c5d964a05cca842c1741821060ac025908815b553e060b032e50a016303bda86431904182b236007310307b61c42413179f27b6da810fedb58041f6e535cec1b64d73b04c3e9529430a05bc832d4820100cb764072ffb5a81b5d642a072ffa9e8130b001df6e3a9ec10cb873805de592e1ce810cb952804ef83f6e56010db6428054a61c681064dbfed6a042a3fa8c8641d64ea3b0717590a81007c9cd5cf367a9da81416bc19990ae86c1dbea76a06576d928102a1cc864100743210401d4c84100763210499c9949a4150842010074211041f9cddd81dc1b90db94e9f81f881c1efc03b6e84106141df0032595017337a70c954280460e322111f848d479098c19dc9dcd56e48a5d0a842c12f72e842410045ad57fedba3190406a90def36e590e417ba57c57d008b88f3aa1cc6411a62c191c85a8bfa9cc6415b0b9ea76a057c47fccb888258ee86c1feba1090404ebdc9643905ed420f00f14b0 0x1432710b0426190e01871ba0b05ed594a1c6c10a60048c250842010b42108041c81cc1d2dd950a410094324041cc1d0186c73607506a61fb7fb688641222061b03b72520194c873a0568d777e14186f061c0367432d57e72532dce810018737b1db7321904600186a6a7061a42e550201c8da76a041c81ce53218a8107650c900061a0032e50810609652e1ce8194cb63a06532d8a81cb8da7b06d8f68ac17ad098632806e1b68ec127a854b73b0426150201066067b62da1b041a8be00061ec3ac1801841901965761ce81068ed8fa7b04bd5da0036e84c1962da1b0763e9da81862da1b05ccae86c1b4c962a06576dce810edcb48058d8187e061b018a0b8da76a0403f6e1417ed94b862a043f6e5201003fb712017ef7f8060a1df10997c81877061e3b68c8641dba32190418785a0ba4da3b05d97692c127942bed7321904035d0d41582c8310842010043213040150c901a7654290401950d41559521cec11b07bd7fa76532190432e5520162f0609c2b428c18330c95408043254ca010fdb6580763a9da81546210a05951c42c195b873a076e3e9ec1c4d862a04029c40410db865804c862ba1b04076542190430a007fc9da75a05fa589d4f0e17c) (cond (Nat.blt j 17) 0x4da8db41860019a72db692c110eb41933262064c4db1ea018ed063d9aeb23b69e816068cbd44b1f0ec84280400b7541938062f1ee4192e063f01929063f985114c0064e0e8418eeb65c74b05dfc18eb101865063a86a7652190418663a76873a220a4007ae06194e982cca064dc18ea064d418e90b965280402e59481061e818e6eb9fa8b057ef21f686c107e543fad96010ad47d24186212737bb6ed84a0610f686c120482d7210a813790018e2064c018a0061fc18a8062c8280036e1c410a81c192a062b818bb0648018ee063ec18f00b12ae1f686c14a30cb84280590a1c6c1842da1b04192dc6ed84a05beddec00628c18ac4b213fdcbfa7b0402e10cc1b84da3b043c83cc18fecb4da3b049fa196dcec16b12e80649c3c8bde57210a8195cb42a0721368ec1b42da1b04ada5bb6d28132b003b65520164380e888ec4fc8f5ba8bc0c062a1ec7b7e9da81062b49e018ae061b08062cc188623b0af654ca3b041bc032d95812e60cb5428041ed52e1ce817f5068003ac3a032d90e017e67ea7eb01fadaacd9018e07ec5b565db74a041ca572dce810c05f17f82310e3008943b594e0100ed6540428c3b550a01095320805536dce8122b7643209069d0c8241 (cond (Nat.blt j 18) 0x11f60dce019b5061bc36e9d20150c2bd344fc9d8aa0013f3b66bd33209cd4300196c603ec0062a9da908c197f062ad9d04c8193796db73a0419ae566c9db74a0419250c94328058c9c42c194db73a043a43b650a01429871a040066a419370669cec5f8c19a42a26e3061f40066b9ff0fc81a44906066a419ab065cc3ec576176200b743504fe9ccac42c13f82a26b2742db1b04abcac4ac0ed0ad007271303a76ae064f8c8c3b419c00edcb3804499c900372e98100dcb76041a0032dcc4100cba3104032dd041068005cc5c19dcee859c03fe0054322045cc4b5fb0ff85d46ec194e881975685c1ad2192dcec13ab065f818aa175061b4bd4e065e0f84192e062fed9328ec14fe660dc8fa7b043ad90a010f200eb7640431205c18a2ebfda7a053c006acb9ed86a043ae50a010eb9528053b2e531cec1529431a07aff71a813b86a83b300196d1c1a9a9424f8063c02fc18f100196900dc96705a99a9439886a9062e020bd2e7063bc18b901188032e1981128060fbb3f6da812af003c483a537eb8fda7a042e0de8dc018eb64cb73a0418b20ec642807b3ee1a810019677b53ab96d874a042f08065841963064ac2cc30ebfda321904193536c064ccdb818f836f 0x100000003c1000001f04000017c1000007f04000023c1000009f0400002bc100000bf04261d8a01098763804261d92010987658040261d88100987640436a1da010a98768042e61da010c98768043661da010e987680401d95041000004f04261d0201098741804261d0a010987438040261d101659874a0402a1cdc100a763104036a614100754270401d50dc100a743104026195810ba9658050f47f8261cc201098731805194187500a730505ce884281ba732190729cc8641da7321907a9cc8641fa7321904029cc8c16b07bc2676be00a432704d9d7f8ef1fb371cc864100c7435044f818bc062f42ec5f9a438706b85a018274391b0)))))

theorem ok : empty (outer blk 19 700 20 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 19 700 20 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v890 : CC8.value h 890 = h 3 7 10 := CC8.value_turn h 3 7 10
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1144 : CC8.value h 1144 = h 4 7 8 := CC8.value_turn h 4 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2221 : CC8.value h 2221 = h 8 10 13 := CC8.value_turn h 8 10 13
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · revert x0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1656]
      cases h 6 7 8 <;> decide
    · revert x1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1929]
      cases h 7 8 9 <;> decide
    · revert x2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18, v291, v564]
      cases h 0 1 2 <;> cases h 1 2 3 <;> cases h 2 3 4 <;> decide
    · revert x3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021, v3294, v3567]
      cases h 11 12 13 <;> cases h 12 13 14 <;> cases h 13 14 15 <;> decide
    · revert x4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110, v2475]
      cases h 4 5 6 <;> cases h 9 10 11 <;> decide
    · revert x5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110]
      cases h 4 5 6 <;> decide
    · revert x6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291, v3021]
      cases h 1 2 3 <;> cases h 11 12 13 <;> decide
    · revert x7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert x8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1144]
      cases h 4 7 8 <;> decide
    · revert x9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> cases h 8 10 13 <;> decide
    · revert x9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2221]
      cases h 12 13 14 <;> cases h 8 10 13 <;> decide
    · revert x10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v890]
      cases h 3 7 10 <;> decide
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
