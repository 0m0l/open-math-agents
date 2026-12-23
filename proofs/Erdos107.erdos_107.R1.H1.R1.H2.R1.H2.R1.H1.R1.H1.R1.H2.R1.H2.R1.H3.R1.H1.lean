import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1

-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1: part 1 of the decision list in reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,true)],[(1690,false),(2236,false)],[(1690,false)],[(1400,true)],[(564,true)],[(3567,true)]]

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
  (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x42e1d52010b20ba75480421d0ca01dcb87690428dd427631a0509d94681da6310907699442410ba65480799508241302af6a584241da9430905800feda405d0a586c10ba9428043faa5201da75109042ea5d201a97e65b050a5d4681003b6a6201c2da91a04eda7e65b0402a58441742a61b0610a586c1c8da74a0432e10a010c843280612e98e81002e9d0a01da74309043fb69e01072eda610904183236a5e81972a61b0652e98e81974a63b04025d08010b974280432e50a01dcb97090400875428040150c801543760b042150ca0106fd9854090772150241c5d964a043fb662010c8532807b6584241852961b042ea14a01da853090576dfc5da94a0432e14a01ea94309076e14c24185b964a0616e98e810fea98804183b6e58241eda630907fa98c241c5db94a0721f69ac1d97ea6b0650ae86c12b1765d281009742305f6dd036a1d8241dc8760904025d80c100a7603043fb6a2010c8752804321d520100c875407b6a58241dcba6090549d8c681542761b072f6a6281a9631090432150a010cb87580615258ec1db876090402e1d8c10c54328043fb6e201edb760907176dd281742ba1b04321d0a0187ba64a0661d0c241a6431090549d0c681 0x5e16f0ae631a40b040180190c0c10065301041b001d9408160321d42010261d8c2410620054205040150c1410fe12016e08753280401d4c0c1142e049449841230f85328044fda00f875404f06a0626c0504904f84e800bf06f1611240fe164167441f04f8916f007643004181a1330fc0a10ff5029448181251245ae17592c112885ba64a043fb21601165fea6409076dfa9ac1c87ea6b0459059859400a400743220459435fb6990e4116612516713003721d9241876ba4b04321cca01070873a40b040c1d960a0614e582c1753960b0403b659410ebc8d975a07217592c1ed9764907b590c241200140190c141006540304500765440409876409041d90ca01a964309043d1a843960b06152582c10a50f84328041982dc1a403e1d1010b5437650a05d0e582c187fed6a042c0193235d52810096505041cb2365d281829651a07b5944241c8d654a04198600da982042c003b65d41d97e65b07b5d4424114000da97506a5f596c1066829751a04007d00974220772e5da4107c00025d800100a96030438c02990041dcba409042e90ca011c3ca610c4241da43109050c5d82c10b8432804acb8da4b043ac3840829431a041c661508241542760b04021d5181) (cond (Nat.blt j 3) 0x41e07f772e98e41306be0a5d0681007d87dc7e0321d0601228527641a047e87f489aa59042410c6e551b64c8861dae8ec11fd1f71fa030b6586811b716d0eb1bb681be16e5d2810b8741a30b05d06982c11fc347c7b6e5da41854ba3b042d43f6e62010c5430807e9904241db7fa6b047e000098741061d2e8ec1dc8743907b65d0e41dcba309047870b65c681961a30b065c68c2c10620630021d0c201517430a04321d46010f875180721f65ac12c39bb5904241829641a076a590e41ed96439043a45e0006c0054303045c8781e0b906c0b31750711ac3c4b04f05e42ea10a012048c25d0ca01106c03e1d4a01c87d64b042f02b40447912d64310906a5f592c1006fc3c83d849616ea52811740fc0b875280402e1d1012c3c0cda8430907b6a5da411a4004a42e46ac5a06b85a81fc5ac28c5bf2eb592c185ba74a0439fb690c241105db21f692c1eda6409043c41a451a3005f9d4a586c10ba97580461b1743a60b06a5d0c2411ad17e17200764200418c5bfa9908241003a46b86b50c6982c11aa17a001ec2590ca010a64328040190c8810087645076a1d9241063876a94b0772e992411a316d16e0ba632807b6a592411a3173a943109045d61da50ec1 (cond (Nat.blt j 4) 0x45e401d944010ec0261d90e410e706900da965047f03b89a43b49ab69904241247b88fc71f4dcb8549043e42e14ca011231240fbda97639049f47e8a8ea1758ec126d66a5fb5ac1009985943e83cc457b6a50e41007a08e471ec64a1fa0fe27d0a2073bafed6a047d46e802a58cc1073227346a51074eda910904d82ba91a04d64ecbafe6b041cc01e300b8754049e02e150a010101f10f51ed2200f87428045f49eda965907b6a58e41270819650a05d5258ec10630681e3541960b041a82ea55201da9e65b0401f9269d358ec124aed63109060ae58681829631a0772e58e41002f76a5c4241cbfedaa043f2e62010fcb828045f20ae5c681007803f6a620116f2611fe264267075065236dc87639042888b87b47fc4d07b04a878c8808901847e520c8f9d4a986c11ae1a96c00ba752804bdc97439065d294ec11eb0c97528054ca986c1fda630906a5d50e41076532804ceda6539055058c2c11a5016417650a0505d8c281eda6509047ec684c1bf1859891ad008b11dcba659065c6982c100a9653041984dc4e080875418045d5d46982c113f13afe651090799504241c87fe6b044d03f210a0100891505d82c1226829541a07236a5681954a63b0400e3 0x4b98cb21dae82c160021d50811431d0ca0100c75410421621640781651f1006a48907f8b805e8026410ac01a8bf0b8a5a90c68113ddcba439044e87b84a449cbfc4a0c88af4c94ca003c580be6a5d442410076520054990c68107412312414b8614a4c6c12bc931ba0b04aea1dae4ec12b62f83212fb2fe003e8b83b6990641641a30b07a9904241cb9da6b044b8b9032e5d601123974ba3b04be8b9000b31342e01b32b11bc2b20f32b600021951812382a90864328048e88c08d02131649f032ae2722741002e82e92ed2f0002b8aecbac9e48f02bc3a48dc02e50b00ad12e2ba2781b62c2bcc3723fb5e810e51088145d8c2811fb2b5754a63b049c07c49bc0975a64b049f442770adeda6319042b95098c6c10b02360b10039c2cc2d3b65942412ae1ee26a0bb2691f31ed00afc3902d42d02e49c82dc3f0842011f61ec00fc824065d698ec11eb0b90875318072eb596c10b5531a60b047b212e94e811e5261004e099c4dcacc0448b09e49e82221688900144a8ac489069321fb5ac127b0701b61280ba9738043ec3e83e451222ae22158025d0c41004c44c84a76a5d92412ab2280b9a85d64b049ec3d5000030840810f7819430a0450764308054590c281))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x723695281333dafe65a04cc3f98c4241135d398ec100be4cd3235d0a81eda7439075d394ec106672a651a045cf69bf96c13ff94c424100bdc7a431311f93a013070889ca5946811322af1792b013317c134135003fb6960132c13c13d2b92d92fb1ff60bdc7f8790ca85944d69d354ec1da75439044d0cd5ca58c6810ba13600d6540042e5952010fed548076a594e41ed53109041d94c601036a5d0e413282e42e32a212b0ba2aaa54d63b042e5d52010ba542804dc800086542041acadcca08b100c82108043e08420100c8524040321c90100f8724049888e0ce89cc9ac6bc5c84c070feda98044986c049dca5906812a20ba9728042e5d4a01da97539040230eda754905ca990681c8da72a0402032e02703622ff365060bac870a04bb81c002b30a91b0da96549042b03fb20a012222691a982c961a048cc2c499372590e4117f1a00165c21e060ab82902a07fc6988c49888cc01771790ad17a22600020840010082102040260404120029c404100a8101061da842c100ba70404032a008182ca80a0470782ae0f023e3302ed33306028e2cc345b45bc28c5c07f00dcba109041f80320404100ca10104032081410fec80804032e80c10712a70e9237329 (cond (Nat.blt j 7) 0x100731010401d040c100751010401d440c100761010401d481410b8750804af43e1d42010ba7508050a1d4281528750a04021d490136e1e32ee2643f0329087210804e98f94c8003b698410cdac021d510126b3fe2f72623b60e62ba0b00ba0b51ba2641bb0b63370b70b80b900cfc01d0c0c114deccacea8ea4b9cee843b67c880ccbaa5d0e413ac3e51fe00fea65044d000f41fb0ab0ad0b52f023d00db08f853a41b40781b50754308042150c20132fa75d64b048848e42842b42b801a226a0ad729431a041dc5d0994eb41c47bcde87b8f06840000721000401c840810b900841010402144041008610104021c40410084205042ea102010085205042ea14201008760304021c81410760f832f3a016e0fa0f93323331a83b532836c24cb0433a22c1a036133d1722ee0660641741e236d17e1e184ba93a05ada9e63b0403621a42f23710f837000eda6504e803e0032e088100c8213060ae986811b2001c01c4032109010710732e56ccf05f8bb06f4dacda8dee54a986c136bc8d952a072365ca8100ed95504ba502e62e720ee7b5d50e41c8d542a07235d4a81d54e63b045e0ed0ac8da75a0769ff9ac1006a4da4bf7d95042411ab542a61b043b769fd96c1 0x12bc010c0cd2e36a5e811403b33753a1876a43b046cc02290819cae0cbcae41c91c4bb51b8bad2e4ae89852c12cc000c542407176a4a81c5db82a064a90c68100a9213046b372e88641876ba2b041d884201260ae9068100a4103045ea1dae86c110aad2c801d90401417610a04fe8aad18d180018ae4a94af074b0206b717658a8124ba0013200842130438c0321d101874a63b04ad0a80adf72e8c6414aa962a31b0469b23658a81759641a04b8002262ee475eda9619076a7b5ac1874963b04784fc0bd210a582c137b741960b04021d09810b87418046f8fa0885d658c6810713bd4771f107b2260ba940804b84025040414330fcb858047c90b9caea46810c5210807175d0a81c5db72a06dd358ec10cb7428072dff9ac1cbfed7a042e82ec0005210004014840814c018c404100641030401944041006510304bd001d9410122d527650a0401d945012f25d80076100042e9d060164c990a0d842e9c420164ce0029c84412eb1c33220b000a9643043d09ec3d43a000feda2804f803ac7c28b5946810b52791f000ed655042ec3a8dac5d83ac3b03b4037d0f95038d0c43b4fa43a07b4bb49dc7b83a4da83a83ac3b0000621000661d84241987620905c)) (cond (Nat.blt j 9) 0x1014c87c36a1d864118cf95942d92bd2b002538d4c003b6a58100da971076a1d8e41da8743904ac8ce42d95804a52e9287b65c42412e8842971b06a1358ec137a03b6a1da410b72ef52f532387802c0021485810082104045c0784032148410ae87a432a04021c80c1008742104cf82b0cfc8a44e001d9098112d32a3610ac87ba42a04321c420107e4ef5330abfea4209048bc29365ba92c1879641a040009821104a327a97521904c9c3808a1390895383b64c42414becbad93b052e8c994953f14893fc04f2dc8761904cf93a92a4d88f98d808d82f08ad2d4be08c0bf8025d48811b495ba64a0432e54a0143100214842010ac0085210061650ca81066c5da82a052dc02a084c13a206906a06b18ad0cd5384ca9280ce4c0b34b247f476942a61b0428317650a810f1d94e63b051fb1765ca81327291c50f0f16313c01958025d95c108f1460ad003fb596013bf00d96520402e165906814a44a746b46d0924782ed2ea2fe4f53211f200bf0baa165d0a814b70680bbed97639052d11ad0c87c09eb17699281b84d63b051bd646582ba71a071769d281eda7109040a96420904c93aa590e41c5d642a05b4a5d64ea3b04183fa8c424100025d51415aa5d04241 (cond (Nat.blt j 10) 0x4015040c10875108051d021d50201543fb656010fed978055d403fb648100da98005393661d8641d9876390766108241d9874390403f6a5410a33f613f00feda604dac6c15e4db13a0723bda9754904cb5456100b9754044a93ec2e5502013f0362954d63b06617592c1564009894910a098765d04241975d64b043e1d06013ea4ae001a55ecd9cfa15d0ef539cfb11e9622653157e23c36107000dba7004d852f474ff42312c1653e85641b0b75d64b053e8da03f2dd6010b8742804fff72dd0e414ed0ab13485b742a04022a00da9730403aa5d410b97418054b802e5d10175b974a045bfa9d042414e60b943280402e9d58106532c0ba540804196a5358ec12213be0ba9418054b4193b65042413eb4b5cb8d94b0449400630f943b3315714fe00fda65055cc700a9613053c83f45bc400c9821047fc3248420136b076071006d46bf236a5281180dcba619053d42e99020100641010404f40751acc8d942a04df51d0600cb85204d8c343a3bcfd64109046ec88088404fb0085424046a41ac6ad4fc694c8c6986b46a06b86b06d40107ce1650c68107a0704e14ac1b34e31ac00fd14dd4e558032144201192dceee5d0c4241759210a0420e353b53e0aa0a7 0x16640c8540804cd151d8ca8132e0c310c82012451c0532760b0465fb625031365ce81c4da63a06a5cc8641632a10b0551cc8281018f466275f2ed976190465f40c97328046004e0fd11d58858c974fd60db880074313041d17ad8e4150c82015f4622ed973190440e85bc4f3327610a057ce165cca81001a01952944e57c4038210c420162f36362d008542204215082012755aeeda74190612e9ce815b0eda73190509cc4281010f25d29cec15b3a97421906a5d0c641423007542304150c42013e90d97528053cd881888462a3bf460076310807b658c641010c58a05fd90a8c6c100a7313065928c6c1527310a0616590a810c85208040004210004010840810c04f04b213e47b47c4a15f45e93715f100d9d3004310004010c40814ee4e85fc437651a0429c6fc90bf616a86007654004e0096545056917c848169d38d6a89295954b55c51832e3592c10a016c5b85761650e986c14610f55ad00f3be5e20f87548054c4b4295b54ee4f35a657319d0e986c156c56a4f35663bf015c09ed4e8e801854e16b8e876dd0c241743961b0610e586c14fa00b9746054ed48c1a8cfd0d36a50c64152c173431579543761b051e49b034f34eb005e801504041)))) (cond (Nat.blt j 16) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x11e45216ad531760b05af56a096776e00854108052f151d8c6814713f73f44bc3280c95428043a550a01327c95d63b0403b655c132c829531a04c88da0c8000d88d8fc7c5d298c6816794b757801ad4d4693ef6b867366000d643505ae80150c1015a86750054100047805d45cc700a7435058c8325d0a015e51eac97d63b058f46860a5cc6816aa731a60b0401eb5232f866f2ff66b1bc2601bb01ad88b14ad7dd8c0321042016aa0063103050f49eb2eb58ec13ba6ab6ae678663676666ea64219058a478d8ad8c828212e8c6816271c7940369cd41018cc28929426af192e42b089c06704b900da6350421d04201eda3109049019ddaa88a52d1aad9fc8882959f02a46a00690f8029d8cc1876a93b046dd28cedd9d19d91f52d07fd9f64c68c2c10a3854931b0431504201669077974a31b05a8d49d042816a30a207d0a1001c8025d91c14a909741080418403261c4166d67e1f44f35f8341d0310c42012a61508641674854973b05753d0cc1ab426310a058fc3001c41c98a431508201427630a0419e58e842c1873ba1b04cf0037b1d9a8850029d84c11e23a3343fcce843ccd4844a000190c4c15029261d8c6410f60fc3c29a6150c6413c6f832e15201 0x14c4b29d4c8641849732a04214c820112a01af4210c82016606ba63e6656b8ed7531905b857c14c9842c101af0295000874220402a5d1c1425310a05ad4416416beda65190479daeda81509842c10048c250c42016b31e44ff753a61b0652994e81849753a07b594c641c97d65b040009743305ad5ac8ab9295aa058d9ed9f1aa83ec21d0820133f429310a07b6a4c641004d801d50dc106046b67a57e46c975421905e44d0bc09585ab0490aa12b84f448406f76f909c85bf92aca9caa59d1ca802a61d0864157d67227ea964219046b4a91a846cc99c54aa759632a05c843a83f3176e1281843ba1b059fcfac3840a963219042a801d8c8015e3019f5c801949dc3e93d800f70963108052cc1e11fd6a1bc9d64c42816f400a9313053e09d00214bdba0627f47200a9635051ed3c1bb9bc436fa5246fb2720f70f5759642a040742931b058e01c93cd49006eb0630096437049d11e1bd5bc18fda95aa0052a4ff6755bc069475271468749631a058f54e11f05981858cdbb49e9aada9c9f09f452a074ba93a05d2e8c68100da93504198027d27e337338019edb911c5af51bd9bc05364a16e16e406d004310104010c40c1063741b13d01b43d47d166b4) (cond (Nat.blt j 14) 0x153f7b4c4d963a04018c804136d6f77a8eda620905db1be5ecdce85b03f2e12015387a885ba62a04d2b5628c4d752a0454ed75ba63a0432dd52013623633fcd75e63b040531960b04b0ba9538054d8000642110661d886410a157773747b3a36ea77b1bb6eb1226ed7a72a65625e376f6a81604c00c840010e235ca41f43c4707c0fe72d52c77c520749653a0550a582c16f552feda9539054bd0a54c681e6531090406f40ec0d9742805cadabd7b9aa1ac54e54d4357b4b4da6e53b052d1ba5590fcd084fd000e352c0ea0dd2e98e8172532f6bb0b44273ed01dc93ec3a8fa43a4fa9098fb006e26e11d2bd4a43b5ccdc81bddba9bd9be5bb97a54d116f86fa0ec21bec5b80210844100d653505dbd2d839d2e03994ca982c10e462c0c97548052c801734aa06a6e95e452f75af7b65946410602c81640fe849653a0452256f90ba6508061ee98e817336f232c087310805bbc6c0f352b04c18944c973801fb6eb6ec6ed6ee0c84208059061792b188d2b94c00136005431107721cc641107f47dc680691ba5bac03b1eda751905b8c6a54ec06b30ba653805ca7995086416e029b9c5fd0e1d46816e46fe13b65d46414a05f92c48021cc820112312500365d5201 (cond (Nat.blt j 15) 0x41b3b69886411acc84d63b05091fc5ef86aa0ca586c1932a61b071364ca81331504c1d52986c1532761b061254ca81009531304d060a060fc875804182500fcb84047a43214c6015ae547210a04547b7b517c3950c07cc4267b434647ad97e63b0490ed21cca982c185ba73a040214c9017e032c621466017ed1b83f21520146c01f9c1d5ef4ca51ad7f918d1b313654a81472d95e63b0407f676654021cc9813fb7a9c4d972a0450703245bc849752a054edca54f01fc2e57a91d0c5d942814741b65f94ec101fcd7a57ac2aa125946810b2c4da73a045a6125cc6811660a453572353607900025d0d41009742505066e65fb4aa372e98a415f15e257172a2a100a9623061d298ac15705e2732960b0615258ac1754962b045ad812406c7337e4ed6321905cd5ddb21f58ec11a70630087324054a8f9c025c84c1eda92190616ea4a8184ba92a04bb58660569690dcffdd75ba93a04df5b018d9dc45825d28cac1a97310905efdee72e8c8241eda321904321cc6017bfa9754290578d3a44ed3a05f139ea58c824187b963a0406361c47b87657bb7b2754932b0559bb64c86410e12b91775be014b558b698c8641849632a0405351790ba6308042e98c601737 0x4a87aa5cc64130583135cca8117200d9742041876060e57bc3fb5d201767179d7e653a045ac03a995c117cfea5109041d944201009b45bcc9d946811630b310183216b4681692ec00cf59e25ce986c167916c0b0732a61b045802c005ed7206317eb061f1fb8182f0bb26162e42b13913600973130468216ea4e81085310805d4e586c1739532961b07994c86410f962e0002a58dc10e6061e8187d201874061d4abc2237148edbe06958a4027d546310a05a808e0ff17932a31b0402335b12371a1ea63219041879061908d48ed51cc428123923c56776222c018d018612775ae003cc285fb1b9d8c81872c4da93a041874061ddc67327721d8a416316b2060f8fa3b65886415aa060e87bc3e1d0a51f187ba62a048b51b8390c378075061b01dbb65d4e410875308056bc0194c0c14e700a65340539400c875380418620618c9f6a5950a4137c0c8a1407f1c785d52e8ec100e859b41b19f8fa64ca8c2c1972a31b061524cac170888057cea631090418611b9fa63109058c6842c1b87da6b04182c061850bd4c018650db85480418c7f1072259fe83f6dd601972ba1b0616e58e81db9fa6b0436e5d201016e47f4183a0a40a847417a1f5006321304018c8541))) (cond (Nat.blt j 19) (cond (Nat.blt j 17) 0x10097534042333062d8407106a65a13c2e76dd2e513e0f507227e001870074310805dc01880330263003e418fb063f5fc03e86e0ee9aa0ed258a986c107e32b0ae32d2e142d859632a0418e013606493f98c86414b406a064990c10bd0b818e2000261cc4109731080401cc84411018e92e20da6328042cc18f47e844aa9e8897e3340190c54132623900036a584100eda63054d3f69886410a70dbac18ab0076546057b93d818ee060f9fccacc183f3f93210629069981c91622c4b019038c9b00007654204b77f006432005de44a4019085c1eda64290418fc060e8bf0187f1f022f6930c42108040150c90112300843240612e98a8100c432404aa42e1042012af062c552b5063902f418a700e81dd0a88029d90c176e00643170502c71ae2b32856abc97d64b0401d0c481ed6431904072c007431704abc021ea5e974a62b0401d085c11bf2ac0bc0b2084210804a0b2009ec18a00f23e82af1c025d0dc100974300401d0c801007421504a980070062c9e942ac18757a054b904d42d4150842012750ec00ee83b85b051b66640a90aa105f420b3061f5336d016061c85f5acca9a54e986c1060fc02a33de9cda81870061e807fb3418792c8909e65ce946c1 (cond (Nat.blt j 18) 0x10ba9528054a58c68147d00dfc1987c02f430b60a50a60a70a91a1010063adfbc9fccb81a07c486f410183d7b3063f81870061953e82b01b4df8ebc7bcdccd9c1d084201065d1d258ca810ee1a7001967065a066fd009643004a9419740a136f075067064a42e0800d9647049bc18b7093d5bb0eacd062b8196f3a300196b064b8196e3a3065e108c00f10f875a941963062d5994a0676e2759432a071f6a5281065a002a50c41ed9431907aa50c641065a1996e1f652c1064b41831065b3fa98c64106188620928da0b26a3ccb18d807b77220658819655dd903c0bc4193b064f55062b58f41d0c8201060a9e87ba94a04196d060b8cb50124065a0ddcba41904182c060f8beea590c641ea64319061ee59281c7d964a076e7a9ac133fc7db94a044365363527430a04bc190e842c162a011897943ba1b04bf98a00973a41b0650e906c133c43e33e019b003699141334eda4319051f4033e33b6a50764108046ac1e01c41801841902cc02b16af0a6310804018c84411aa34bc837200638021d50e015988d4ac1923363061cc18282e8061d10b9dac18f7060c0cd818b91bb501b5c785dc1805841d43e0a8405c77f476a063d818277fc0ba4c02990d41062661 0x10b8751805bd8183956b0019bd0cb86580419e6067a018a30669c5f46c019b20678419e94e356e4e50dffc807e3e40ba3e03343a228281ab019a20a1066a54813a7653a8ec10019735362bd53c0764208054e93e2192e8ec1c8fed6a0432190a0101fe365ba8ec13bc3b832c4f800ea96504197900efcef1c9828c8b43e81803cc38838c3903984f80333731241823066b819b10cef8eec01d90dc10a122b0f8783c43803843883904f00063dc1875556b81b5d3ad0658dddc1867293845061e1fb9fe018ab2fa5dfc9d84ede1e590a817624b55ab63c066a5ca98c68176e668eda753904017f0668418761a023e460060d1cb92dc182f085d419a60a94b201cf17ecbd5ff818e5060a92c54f12cd2dd2e00064801824385f4183c7e6065fc4fc19a046c759630a054d5d2ac007653205ccd58d82bc0b4965a63b0419aa0b76fa07d48193f4b80ee4e0063b82dd0ca0106584d06494192e7ffcb7d64b054db17610a810819a00658c19a31784af066b52c1c992c57d001bb6ff75ba92a05f3fc06684ed72ffb6281cbfda8a0418beda9fe6b0761398ec15ee0018657bb064981878061b5ef880639001d0c90157a7e424025d50412e5ed6421907b6a5524172a3a0)) (cond (Nat.blt j 20) 0x402dd9101b8fed6a072a7b5ac1282e190a010fca988043fb2d6013a2cafed6a06d7299281003fb2e201068981a2908196e0620e810042f4ef3a3141929cb7ed6b072e7b5ac17ab45d2e58a8101a7b336c974d63b04d473065dd29819b64a96a7472065d0014c40c17ad2a1a95d63b04016513e12f984d63b042065890cc1965064809b8600ee48bc8c018767760018eb185884ec8b44b02ea152010c9ac19620b8753804193e77d3b93b677022d772014ca12e58a8122b7ab2610113ff4bf37338dade9c19b13607a65aa065d72e7592c1065e83f2dd201060e51e419664e047c065aaa365d281064c41966a97d63b0418fd425ed94219042e5cca010b97308055fae17652c1ed73209056f419a24b7a54d73b059c90b8025d4541dcb7519059cd1c019e5674001932065b819772e24646662ff064c76a58c24177c5771419ab06f328329065e95098c2c166766866966a66b66c00192d06b5e4a87d64b04f881b0cbc19783ec5c2e590a01775061ed3a9781de019be663679678ea975390404b0429065ec1b88fd11657e04019296b90675e06ba06f0c19e10818bd062a818ab066dc18fb6be061bc1e14b019bc4ea4e801cd044b65350019bc064a1cd01831769 (cond (Nat.blt j 21) 0x1dcba869043eea62010ba9808042ea606010ba9828042ea60e010ba9848042ea6160100ba9820772e9da410ba87580772a1da410feca88042ddbd03fb69a01067f81a6b729067a0182e17d4ef00dba80041a6653ada87629054f418fb068e8182d5e9065c038baa588641066a018b5da8643905d473da96319042186e46c81d4a9068caf01a2b07906588a981edfacb8c19ba07a7f62627e90019b816a00a8745042b04c36a10c6411a9066b5fb402e19101069dc1819014d962c18ea066dd20f4da965190454eb097ecaf500019b347e7ee066a41a6b7b64374690fea858052950d7aa1cc641066e044370019be0638819ba0f62e6066dca27ca87d63b043066bc19ac0b8732805fc50d10c805f42b6062e45067e8cb1fc0cb819ab063f29d758ec10019e8067c52f8cf369d0c6417f2663066a91810d09d818bc2b384b963a05fb372e59641dcb96190419f12bd32c0065323046f418f50019a7da7421904b062c019b2067c436e5da9751904196b47d0658c0068d51e10b90b10ca12e5ce811a7001928064edec91f5efc19ae1c02b4751ed1f019f0690065fc3ee1d60100b875205ee12bf66150e410b5432804343c4fc3b04ae4b65d086417ac066a000ac06c 0x100000003c1000001f0400000bc1000003f04000017c1000007f04000027c100000af0400002fc100000cf040261d8c10087650043fb706010fedc28043fb712010fedc58043fb71e010fedc88043fb726010fedca8043fb72e0100fedc404000013c104321080402a61981dcba9690402a5d841)))))

theorem ok : empty (outer blk 22 700 23 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 22 700 23 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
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
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v1690, v2236]
      cases h 6 9 10 <;> cases h 8 11 12 <;> decide
    · revert x9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1690]
      cases h 6 9 10 <;> decide
    · revert x10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400]
      cases h 5 7 8 <;> decide
    · revert x11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 2 3 4 <;> cases h 13 14 15 <;> decide
    · revert x11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3567]
      cases h 2 3 4 <;> cases h 13 14 15 <;> decide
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
