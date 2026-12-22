import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1: part 1 of the decision list in reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,true)],[(1690,true)],[(2236,true)],[(3567,true)],[(1111,true)]]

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
  (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x5d2a58e810875318043210c6010ba7428042f40fe9610907fa4c4241fe951090769fa5ac100da870043fb61e01d84e93b04f0cb841806106a42c10c1e01e81ec829d2e98e8145361401f07b0689854109041a42ea15201728651a076a3a56c1c7da84a071f6a1a810c7431806196a4ec174ba53a04818000db8430612e94e8184ba63a054caa46c1631a90b041d94ca01728631a0761ba4ec1141a436195201c7db86a06196e8ec1001815098c6c1c7d865a0431d50a0100288c0c87548061ee99681001d9506010a1541a90b051087431804507e2d05d9428174a953a042e9d0601001e32eb65ac10c87428042e995201427651a05946a42c10003659541ed9653907b654c241076530804087a954a061ee95281ed95439072eb656c10261950e41e965439042ea19601da8e96b0400c7654804031d950196541090431d50601036a4c4241eda91090612ea4e81842a91b0432e10a01021ee90e8187a943a072eb652c1ed94309040431760b04321d0e0147b65902410a96438050c5942c12d087a965a04000c874404bed9610904c742961b042a594e01c8d974a07994c4241d97e65b0400c875180421d50e01c87d96b05950c4241ed96509042a595201 0x54c9906c10ba5328040137c7d965a071f65928196431090429180e720e3cd401cc3fb61a010e907000db872041b4f00db867050b65d94b072ffb5a810cb65280400ba6528071f699681652941b0769ba52c1180652a90b0769ba56c1c7d652a0419018bfa504241da8e94b07597a52c10e30fed6180403b61941861a90b040361848101562a951a042e9946016bb699524102550c4241a54310907550c4241e54310907d50c424116bcbad54b044a05b02e90ca01132c7da96a0536431c8420168031cc90100c7424076a7952c1c7d954a07b6544241432951b04025944c1c7d943a042ea50e0157b6504241cbafe9b044b58aa50681e96f54b071f698a81cbae96b0769b952c1400d987219061ca546c10fed988076a5442410802d20fcb878061ca586c1cbfedaa044936a3952c10b60770b886a954a042e5ca190681432651b05906a42c10ba643804000ba872042e61daa42c10ad0f2d96e54b042a590201002ea1ca010cb87280402a1d8c187ba96a0772e9da41dcba9390772ea56410ba7548041edd46a42c1654a93b041dbb6590e41ed96549061ea592810a965080439c1e021d50601428751a055058c2c10ba842807b658c24175a963a0612a58e81) (cond (Nat.blt j 3) 0x55064c2c1542931b0403a595411af0ebeda930905d2ea4e810ba93280592ea4e811ae1acc7da64a0489190aa46c1728431a0432d90a010f90bacbfe96a04ed64e93b07fa4c8241036a7b56c1129eda953907b6a54241125642951b061e54ca81879531a05906542c10ee0ba642807b54c8241c7d642a05aeda643906d9354ec10cb64180590a9da9fe5b0759394ec1fe5310904022a0096541047a431d50e01eda9549042ea54e01183a55582b429dc0a5852a91b0594aa46c10cb8528041fe16ea528107d6c2a82f029c0eda940907b6a50641da9ed4b054c6502c1651940b0594a502c143b50c42410765318042a02cc2a41fb1f6d8a81b65d43b041cf2ff69a81071da9fe4b0759790ec1062002d996ea5281e94310907e50c424106ccb6f94b041a802e190410760e40730a800c0b22429e1ca506c10be0721e2073175060136c7da85a046ae196a52c1851a90b05ca15068112f0cb85180616e99281173063002843002fc39c6b030372ea52410a75403b658c11b70ec00fe96504caa5868152a961a050ca586c10a96518046d3f9944241c7da32a071f694a81cbae65b076ba50e810ba54380403fa5141da5e64b07f90c4241fe641090769790ec1 (cond (Nat.blt j 4) 0x12702b74c4a43bd4aea46811210f00f112b1acc7d542a071f6d4a812194a4c6c106db54d93b0432d50a0100cb654072ffb56810aed54e93b04894016516e164ed6543904026907654280429d952012a32e722a1e917e22b1ec00eda9504c0ba9638041c81cc79802590c410741e3481d7b6a50e414930750ba94080401d90981009410104c2a206b073542a91b04019040413c2882e9902010710720730752230762250770793c89832d902011b06c1f45d018c0dcba9090772ea46411bc1bdcbafd9b045ec8e5d4aa42c10076526041d884201086b88d000641b30cb87480419261d0424198742090418c416917c287ac019040c11f61a41f8864a93b040168331f595281308d8dbafed6a048ccded65109048df65bf96c113f42a651a041cc1f44fce3c0872931b045c85de1caa46c1065ed93109045889e72eb64ec123922b1bb004f71f69528100eda5507b55042411351361dd122eda6539046e403fa55410a442a951a041c71f690a81da4e53b040069605801a04998aa4c6811361b222eda5e93b05a64ba53a043c17002ea582010ba96480402ea59011740096101047ec32e1c60117000cb874044fc32dd060116023162ba91a0520ba954807a5504241 0x10e526698732090439822a107f0720bd1a8000259514127d1e82fb26b1c8b08b47fc280cd90caa46c1c7da43a07b69042410c2e06b868c8d01b47b01b07fc7d08dc8d48cc7d4ce87dd8ae906811e91771ea1e80048859000e81a10093103076a50424132e083fc58400b217d22e0065103047b8abc7bc5fcac8026226a33a0b0327272431a90b04c9d506813641a20c873280400043215041d50c60107643180490fcb868048c002ea18812392612429f72ea4a41262263cbaed9b04980af61daa4ac12640a92b9ed96219049961ea58a812662385c000fcba3041c4bc0bc802a1d84123a23d1440fed958041c8036a548100518000a965404bb8025950c11e912a008a88c81e01e48d07d01ec8e062ad1e923a0ac23c22e3400e022f07e0cb8758043821e50c68107d9875209042fd50740752301f023407f087942988841f8000c7524046a0036e99c100eda65076d950e417decbad65b040194814100651010491772f916322d42a961a0459458c2a5906010a8169170eda5439072eb992c10ba5428046d89e769398ec1fe63109040d96543904730a8ca235da6e93b05054ba63a04e3000ba9658042ea546012b22ad965420904ad0ab8025440c11ac))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x47c42e9cc601c4da72a0769f94ec100fd8dd6e1f65ac1c4d962a05000c8724049dffa5886410c8210804cd87e96b060aa4c68182a951a043fb612013292ad00db84204e90cf4cfcd84ce4d38f00018c40410e9007610204c9d842810a963080439713594a8128f982903f21ca010c87108061ea5468187a931a04a88bf8dea1ee94e8133433632ed65e93b0432195201c8fed6a04036e137d96e53b047946cc036420da8da0d88bd000fcb84804aac03f2e1010fcb98804accaef72e5964112107b2bd07d12518cec3f21d2013b507ded9651904d8e12e58a8133a084210804baccfc0874a92b04d901d0842010f400010840010042102041ac010c414144cb81d950e010e73692f023d23e23f2602612af2642f12622682b20e80858440f427c2b32a500ac05cc9b50c6542c1004f83c43cc9b418c780ac03d09810ca146c1007651604a803cd0c9d86c140a9910f50f30ba7438049e110f6338da7e54b04bb48d0b849e03a03d90c5842c12e12780e86438040190814127e23a00ed867045bf65bd52c1d6e954a04c98ae438c8ac99c994037c06b075432804de45d02a550e01070339c7da95a04026151c10e50b59843109043942ea10e01409dc32e1ce01 0x186ba95a0432e18a0100cb864041b01a4fa596ea4e812a606fe953109041b0f94017a5508641408d4bfc523e188f48e88ec0fe95429059346f661d086412313be350ecf81d2ea46814c31d042013303bf237438006f86fc4e4de8032ea5411bf33937c1e00be0ef1e11e20663751e42271cad3b6594a41422d96ed5b042d4acd2331ed54219042a58c6011f633d32717532a0ba4318045cc7d803f73f92f13fb3a615086411b13f93b30cb7428049864a91b0473251e83b2338eda865904ed8ca4e98036a1c812714203a8531a90b0533b5c7d864a0431d0c20100c84798ae87b88cc8908bcba4e8400ba862804eb618a546c13aa37e002c960074324061d24cac1874952b05d2194a81ed9320904885cfe952090721b656c1874d93b04032e19813770cb65480761ba56c1c4d862a0618aa46c137e37cda8e93b042ea14e0165ba83a06614c424123800caa1eea1a8107deda876904ec41c81ec310842010084324040310c901c4da82a07136a0e81832a90b049008752404021cc98187a952a061ee58a8187a932a07b65482410e81e6c87d95b04edcdf81adf2a337268dd0db018018418800872108071361ca814873ad3fe1763f3225317650a05caa58681) (cond (Nat.blt j 8) 0x43983f0b00a9650048bc9b49b8fa49c218aa42c10ef14ff92843dd3d8d8d3e43ec3f8d920aa58681125368131128da7e65b072369ca81009bcaca1d258ac10e0307944b038cb8d29d2eb6ba59681c4da53a051b82d5003a5950641d96541905952442c1654931b05f4af965310906594c8241cb7e96b04ef49c8ecc32dd5201c74d93b052a41f42e94c601310b09f313694a8100a5205040294404165b0ba092c90690b402ea46b23d748532a042d10ad18b617a4ec1748632a0713614a81632a91b04b91d6e98e812fd1c03ab3e92360ae42520b8c02a4c541874a91b05d6ea4e810fda8780431d4c601dafe96a04cfc04a300a910307136a4e8123aa4c424124a0a8006acc654950b05952546c1654a10b04a87aa544241dcba109061f6a5a8136e862ba1b04fcd1cf63aa5a8143007f96542190429c01ec1ed46f4b33b536a3b81ee0f73402a595813b627737fda95209049df72e9964123d3b1649531a04eb87f7b54c424137906fcbad53b04d943f09d49ec9e699354ec1149b09a192e8c68100da93507b68c424100c84ac49ec9e89f00448d08d4ea08eca806c7b659064142f3a51f41782371b217a4681f164ba91a04a807c4a203d019419f6a4c8241 (cond (Nat.blt j 9) 0x14ab5a65771f20760875308053fa9d758ec12c0005210004014840812c3fb69e010feda88051c0036ea0011e323e46d1a7db8762905923e47647e2e92662e42e54a126026247f068692887a769d4424108ad47c15f0af87810bd1d004a44a656c27706b06c57556f4f406d4fded63109055ce9d358ec1a8d974a052b95b401e7004310104010c40c100541000401504081076410804010c81410754308041d90c2010bd00654050661950241546210a0401950541006543504998019480415220cb8658048c402e1d84146946c0ab088c4a888c80106ad0d402ea10814662ac46b4f04e122a46e84a962a0531b001b0c02a545012aa26e26b5240af1e84bd01952a46c11108c9a596ea468154ba91a0418c2ac9c0bfc9c401418818c1953cc1982a90912e51d81d5082014b73b843b3703b92603362623f433885ba63a05ca14c68100988a810fc84382a72ea0e00ec0d380ead2d0031d51014b14a14a947900dd403b6594143e52a3752ac0a96428048c952a58681424fe64219048b48d0fac8cd2b0ae038c8d88d4042b4ae523526087542804021d510143de6542190421d0420143d31d2a5868184a961a072369d2810c841080400542108045dc3ec01950941 0x14fd4ed4f5243810eea468114247947a47b47c3fd42b4be012a8fdd1d9094ef7a5904241965e43b0509919909004743f4473179472865b43b04021948813f324a2cc4af47a42247d46346100cf50cd2e51c596a5068100a653504fbd2d91e15956f596e90e8146d17346c86ba43a051e15951d52a805a55a95a75a64252f23eb2f03ed093813c95b53d13e001d3c42c8bf616ea46814ee728510a0432dc820172ba91a05290becc88f9cbf11a4da0bc0bf44acbfb2ff69681013b52b53c6152a4ec15654654660c854280539cbe0bb0d9128321764ec10ae002a594a01009865104bb55f41f4caccb139cab41f93993a43cb7d96b055a90d43bd4f84854f03ed4d004200ad6d6cd3802ea1d20100ba8700459d2bc01d509814a2075210804ff7b5948641fe6521904ad82e94c2013caf0b06c279066196bf65b906c11ee2fd41e640a047c003f99141d96e43b0508c03f7852961b052942ea14a0146cda8e65b04fe43c1087697f92c13fe00ac152a58e8100d963504cacca54aa4c6814663f400bbc0150c98152500543030452ae874963b0769798ec1162328001e045214b9e9631090401c8477247ac9991d46bca06226747f4a72f226f26926b4a80711f0063)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x15385e665a931a04fc16b71db64ec100e953504fec50087647057e4ae82ea19201427631a0452622ae2a72af2ad008b0880ec16ca1f6952813ec5b35aa1f65b5748631a06196a46c15bf5e00018458cae48f4010c8441004321304ae82f458a61950a4122623c06462012033012156956c3802a5948136f3ad3ae5691f114ec42a4ec88c48c02535166529014f97858d821d442010e075a931a055d0efc2d4031d6a4ca81572224009320504024c85410b131963c5e607d5bb3d0dcb9109056ec5a94b43ce18ae46c187d965a045d13fc8995e56b55d5d618c6815af0158fa5950a41654932b049f17b85818d56fc1d87ecbb16d4590ed4594784c07b007532405d6e8ca81875d93b045b71d764ec1875ba3b04028c814156f0c754080431d4420137e00a3101043905e0517a16675ba91a047e058d3c568959c0006521104595594213e1f71f6017b45ac5d55a000655331772f92b76275b10ef0075424043e5690ac0032e1d8106b5e54bf28dc17a94a4024c40412bb3b75264f60ba930804cd84b85f76a790ec14a10754108045f12c8d94d8cd890961e50ca812f6428fe43209072eb50ec142b65ba31a050a51e803c2c0af4a8c2a8a9cadd1ccab432e10e01 0x71f6a0e81832a91b0432e0ca0183ba91a05d20c428158a8d2d4a91a643a51b05d4b763457c0003faa5411cd9cade1d294ac12b9874953b043faa1e01e953219058eaa1ba56c163b009e49d4a952992b1345502550c82415ae4a44404376b142b47c5f00cb870804de10f11fd6f61e484281879310a061ce442c1874910b047dbb6a48641eda93190432dcc2010cb740804889daea4e8147f73ba92a041d4c42010743108041cc8420127b6a54641632951b0590e546c10763208041d90ca01432910b07950c824157b575011b52c950e442c19543219049c01d0c820142a532910b0589fb594c64123552d27c0093ee28000321000400c8408112e005310104014c40c1076510804014c814163c127103fb65a013e600da9620400600765408058a0f84bf0f882dd952016636a7006541604015040410054311040150c8415a553a2ed659531a04b991a19fd8a43817fd8ac6b802994cc10ae08fa598d6890d41eccd4fbc1890e0984bc001b72038c1aa1d64cac1758632a05d6ea0e812603fac86d93b0419caefb68c824144036a0d415e2001b91d01d948201115e50b002ea44811f31393e523f1f74f0865b91b048e0b948a50b47e47f96bc7fcad0fa803bc578) (cond (Nat.blt j 13) 0x10ed738642a04d5a60e9398b178dce0842813fd4a65a882ba91a04bebb59086415a8c3db82a05ce150a81b85d64b0405a3653a91b0431d94a017366f863d00eda93041810dd94a810cb743805d2ea4a813f1303882fe1ce50ac1873952b05ce194a810b9eda942907b6a54a412fb0074302054c0bec32e192012fb36698643090432d94e010cb643805b81694bd1be089d4b5aedaf9af0098732190556e696432190508de66c06053306107642080418508c80703e8879543a048d0029950c156a16fda5e94b055a9087a50c8241532941b0402a504c162f002c4e2a4e963219058ca506c134032e0d81c8da63a055a54a97a02ea50a01fe942090403ea0432108040150c801005430704caea468198532190472c2b032cc8201541ac032d8d0100b865107b654c641cb6d95b040003210404bf4f96614c82416a90cb732804c9432e14e0173ba91a045a031cc4201c7da53a07b69486413c1e00190c5c1c64d93b0430a524b137284d53c8f00cb646040eda651904021944c1748653a041ac031d0d01643a91b0539c010900010c40810a312beda5109043001b155e05e6001a432d0ca012819b2f69928163c5a4006c21e50428127c5205e140194832c2bb6ba (cond (Nat.blt j 14) 0x5ef5ee1ee81c01d41d8da47f8da0885518c828101ca1eadcbd1e5ef5ef1cc468c987a653a05bac930a00032e9d413380ba765804c7b4dcba63905ec5bc4298c42014737b77b57b63b6fe96319045f0c9d946817796e40ba7328057cdcea5468100d54350421cc42016b887a953a05ae09890e99468127816001ca5ee0ade5950c6417b67b57fc7a677b73a06313e7b82b877c67b6ac56d874a93b05ce9cecc36b1e746d3f1068ed9321904cc32eba4ec1330332208fc79879ccd07a6dd764ec132a910a04cc47a83fb6de01edb910904cb5518c4281863b91b0401ea5ef3e06293bf6cc9e61d4c64100ae001d5088176d3a566f7335e1eda6319056f5098c4281002ea58a0152a57b4f757c6ef0ba9108044811dd4ed5f9af00248408100931020432dd96012f600a921504c8dd6ea4a8176ba92a04c8c48d6888a94cc4941d8c420153ba91a058eea468175981db402e995010ba65380598261948641e9652190402a505417782786a077986ba94a04c9653219041d4c82010c75328058ac32d4ca016375eeeda5319047bcbe214ea46c1fe9321904ba803a50d414253696353235706ad4b70f596432090550ea46c1438001bc3cc30c842019874329065950ca41 0x44edbbdbe477200f553a961a054ea50681062890c9842c1061f3fa59064100d964504ce9db407fa6f94253763786f5177176074873961b058061f4052c1ed0a94328041d8187d0629cb9018603605703617a97ac2d8e0b972dfb5ac1cb7fe6b0772dd8e41dcb762905df16e8f0be5ef061d15f72df596c13a06959c02dd50817b23002e95181341f9cd83061d0f06206906773a962a04038f4819403a97460075436046ec31d0ca011b9d65431907b650c6410e63625f857306189bac385cbdba4920186d00a2b85e6061a61daa4ec17f30b26b53dad9ea21ea58e817a9fe654390421d4ca0107200ba74404dc54c9842c1728061990ea5868173a961a0445c0360987431904b94310c42010c4532631b05ef0194dbcdb800627f20630c00a8078216d56d856bced96319054b81cd52a58a810ba540804023632f0ac07007337e15094c428137c0c7420804de4022d2a51e537b06737a230378233863a91b041b001ac084320804310c82013c2a418d953a4ec136bc84d93b04cec3fb1d2010fec848071369ce81732a91b0421cc82010c732080721fa4ec17b30609c9d8ab403a58d416fcc7e965a04890031d4d0110dacda801168178ccf8617d0a93208044f15))) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x10608018a3876b92b061dae4ec15ee6711600609d7a82f4182a83a962a04f8420c8420156f0fc8428043d01922063ccfc818fe3f33f406e420087432804fdc1834019a5f8c1a46f014c8420123f16e5018f5063fccf018b85e8060841824753a92b048f0d73c3e973ded6532907f994c6415f63fa06310eb418f8063b41b485e16686c01d90901063abb6590a410150ea4ac10b200ba54404eb148d0ea58a81873962b042e90c201065543610b056e418e74f44f70018ef061b9d930f658a81061b98fcb85ba0ee8ad8584e9a6150ca414a9060b53f01834435210a0763a596816e8c3d852a040384f5fd7fa59524137c00754320576e10639c1871061988a1d9cb8c4a04a55d05a1cce6194c641653942b0418a106289bf04c46c857bfeda642905d981d908601fe94219040da64329050d8842816fbeda6219044e1d2e98a8162252f014cd7e418687e100ba86404186500a86530549d1a58d04fc4ebf950ca41354de1e994a815374bcc3da72a05ca9946810112710d4b018b806187950c8641060f9485ec9eb018a601950c864100754340418b06ab1f27310053211056ac37bc560060e84fdeabb699064172d36100bb418a706289c8cbd42ea1ce016ee5aa 0x1248063985063a15ac0643a92b066190ca4132e568c3d862a0440652108042b7b6994a4153373701dd3fa5486411fa56100cc0014c84c1006321104afc2fddc07c82a5d0e015ef009874705d0aa46c19843219057e81863062e418641c196e064f81923061bc3887f020619818fc2641060018670c86438041837110c9442c1063e42060981839062cc182b533001827060cc18297f9060a802b01364a3062016d4186606180193a0018d6bc18395b0064843b92b0418620645b66b50087436056c459819655b2063d58b4af0194182506616416216301952a42c1061bd09c7d5fd002995141654a92b04186b33406584d841d50860117233b3f45e707a0b00648018396a33a6007643604a81ab9cf45f46f018b440a886c70f698a81c3d652a04182406088025040c1c65d94b070f650a8132073c652a048a030787ff060ad68a1cee46c11007e014021d8dc10fc8738042ea18e0157776c2c0873b92b046dc182476a7ae061f46f5ee996ea1281007cd7b578418a352012e5ee76e06089fd881ff738541a05cea50681738641a07b6a152417f1061df21b652c17630c865380401f9c7da63a046ed8ea506817ae00a0fcb838055b57a1fdd5b802ea0c813e35e8) (cond (Nat.blt j 18) 0x4029d940100a7652053ad58772e9d6410a9728663369066ac190cd0aadf1ea79a067b10b4196c4fb0818b2062f98d418e863c6380185c0254c5c150442d73b875a93b04ca89994064fb2eba56c1064ed8a0017d17e71484333e251a9cd8019484c10690052623261a436c2750cdf989c24fd5a836d1ec018d8691e95e900377064ba1924cac15b122f0019362b92a437a2b85b1064b3b6a1464100cd801d94481005310004014c4081061f001d4c541653a90b0401d94d81064b8ac47dc9f16856a43218ca0157617a01cf0183c7e0fe953190401b72e33f800bd84f4ab9dd0182a2aa060e4be8cac18f100036a58015ff0658419627a43291b400ba6440418713f4061a8afd0ea546812f2006c19b46b819af5fc064fcc98186f006ac5e48f0193c5fb2a400a76370448419adc4da63a04192c171875a91b04c9d4428100ca82f594ea4ac1063bc01d94d011e50616f3061b542ea1f9197d14d819377212fe0765218049226ed95219043b418656f4623229624060d18c83be1ee98a8172a951a0569c0066882d419220c3d98be1d6a4ac15f13e7065c5dfc884006f873a92b0488dbc07c836ee007652405df080b343353a11cf805ac062ec18bc062f424320b2 (cond (Nat.blt j 19) 0x1064b52fc4d5a843f2e16016fb064ab6e1d8e414be1344f600ba85205be81932064e99889d1e95c88193d6fc5241f16fe064ec790196b85a962a044d53d4193d084310804214842011346a20659c26a02302310a5011c41a2b068d41a26479525068c4789cbf695086411a013e063a87d479078c1a2800e85d00a961605deb72e9864176d73a064c8d91aeddfdf8819203653662682c02a59441066e49bc22ec3702a14018276b6009cc616600764320478419e523c1e24e757b3f767d2325f4065ac45706b458ff95e94d48e313618e8156e863ba1b055d40363067b4aa8d88d9801af0e927026f2650629dac08e819ec0ba6328058ca442c10052b23001d0c9811ab6753642818bd067a0f6aa67a2b41dff819787ff3722b81f0060983a31f594e81060c908bb59506412ac061f402bf3632733620c18ba066fc19e0a65431905fe403390678ccf8cdccec0a6532190594e506c12637fe364062fc0066e419ba56a065e001331af1b02f63f91559818b353e064e419b8066e6619506413eb065d92d12c158a995086413e35635edea932190559178d594032a331063fc022973e6b9063e81834063ed688036ea5410a92108042a4c4201dcb92190772e4c6410ea 0x100000003c1000001f0400000bc1000003f04000017c1000007f04000023c1000009f0400002bc100000bf040261d8c10098765043fb70e010fedc48043fb71a010fedc78043fb722010fedca8043fb72e0100fedc404000013c100cba85043fb2e20100765460402a5d94100dcba10402ea60010a97548040261d5c13ac2c3fb696014be)))))

theorem ok : empty (outer blk 20 700 21 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 20 700 21 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v1111 : CC8.value h 1111 = h 4 5 7 := CC8.value_turn h 4 5 7
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1690 : CC8.value h 1690 = h 6 9 10 := CC8.value_turn h 6 9 10
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2236 : CC8.value h 2236 = h 8 11 12 := CC8.value_turn h 8 11 12
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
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
        exists_eq_left, v1383]
      cases h 5 6 7 <;> decide
    · revert x3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2202]
      cases h 8 9 10 <;> decide
    · revert x4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2748, v3294]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert x5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert x6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18, v3021]
      cases h 0 1 2 <;> cases h 11 12 13 <;> decide
    · revert x7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18]
      cases h 0 1 2 <;> decide
    · revert x8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1690]
      cases h 6 9 10 <;> cases h 8 11 12 <;> decide
    · revert x8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2236]
      cases h 6 9 10 <;> cases h 8 11 12 <;> decide
    · revert x9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3567]
      cases h 13 14 15 <;> cases h 4 5 7 <;> decide
    · revert x9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1111]
      cases h 13 14 15 <;> cases h 4 5 7 <;> decide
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
