import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1

-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H4.R1.H2.R1.H3: part 3 of the decision list in reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H4.R1.H2.R1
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,true)],[(1724,false),(1400,false)],[(1724,false)],[(2203,true)]]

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
  (cond (Nat.blt j 20) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x6a3195281403a03a98dae654a043a83690c60143a952a0400cb97380432e5d201731960b05ce594a81743962b04321cc6010a8731807b721da41a8cb97a040372a0010feda8804e0a965480418aa6d95281390c6582c15032e50e010ca94380436a50e01952b60b042c02c82d3f9948241b9e654a042cf6bae5e8173a952a04369cc601009e6543290421d0c601dcbe65b061f2d52810019c21d50e0107007601950c4241431520b042e9952011c0069068975ba2b05d06d82c1417520a0432dd0e01ea65209050dd94a8100021d0d01879543a061e5952810760216590e81e64320907723992c1dcbe64b043721460185cb43a04000cba64042e990e010630650640620c97328065ed90e810cb975805d6590e8110014c8141321540b0440135299790ec154040654321090594c842410765438042e994e0128007632180421cc8601ea63209061ee98e81025ee99681fea650907a99502413d438325d06012c007653280421d4ca01ea65309061ee996810032dd4e010c9753805d6e99281edc976907fa9902410fdc9880772ffaac1002a5d0e010ca97380436a5ce0197b654a07b72a5a416543209043f72a2010a954380772ff9ac1da9e65b07f9950241 0x1832960b05ccad82c10c83218045b803210d01879643a05a13713687cb43a043721d6010140087534045a1ce590a811c098543290428c3dc032151010f5dc8e65b043721c601010c6d82c10e70e82d3531960b0510cb95380432a54e01942b60b0442bf99082410a96438045e05d05d8056e57992c173a942a0439439c0753962b05d6d90e817b990c42411200fe03a990ca41ea6420904490c55082810875318040987432905d0ed8ac107c0854318043210c60185cb74a040321d1010f30a8036a7992c1b97e64b054ea50a81daeb95a043694c601004baa32dd681531760b042a14c60103fa988241fea6309054ee98a8185ba63a04214c82010165c02e5d5c1974b62b057619954b60b04c5d08281731b60b044bbb72a56411f6df996c10a312e0cb5438041c950ad82c1a8db73a0450a83218040e654209044a60e550a811260a832080448ea32dce810150e58ac1543b62b0432e552016e5c6d82c1973b62b065d6d8ac10ca97180436a5c6010a9731804c5d482810662c1d01b7d950ca41007431004cd97e65b06e5f996c1b974109041d2a365d2810feb988058eb7f65b043cb6badd2812890160ea0eb0e7073431760b07b59482410a8431806a3595281) (cond (Nat.blt j 3) 0x10000c84081069875963b061d6592c107532180614e58ac100b85340531fe0a732180428828c2c829078c3ac29c6d81b87a01d47881be9f2d0e8107000dca70043fb69e010f687a943a0468832ea1e0100ba8570694ed8ac11c372a1e01a8cb43a0436a0c601daeb98a076a3996c10ba0f50b40b30372bae6c1dcae65b042dc3294c6010b00af0140a616900973210402e1cd0116916a16b87cb95a045ae1ea5968116b16ceda932907b6994a411f2493547886739542a041d508601b94210907990842410aa02552d8ac11fd1ff0f8fe65429047f47ec7e432a4c601167319420a06a52d8ac10032e1d60106a7a1ce58ac107313813913a00a8763044e83720c60113a13beda64290460a417e1aa1a6307902a7b72e9a410770cba988041dc316b34e06ceda95490400f012b036e7992c10ac00dba9704036ea40100dcba30481bb0a00087532041b803214d0106e083a449001a616100e654504025d50c1754962b04799f001c9d6a50e8108532180432e9d60185a943a069ced8ac10dca85804329cc601edca76904017d0c7321804021d0d8141400c743407d90c4241067164b87e64b0771f992c135d72d0e81343f71d601dceb98a0773fae281eb9f64b040 (cond (Nat.blt j 4) 0x10b33d950c8641e54321904aad0c5442c1235276db9e54b042a1d0e01008742404482a36e5e8122e00a87530418c8c48bdca594681233061dc6510904b8dfa7c654a04b90369d0e012e507bfe651090402a10a7543805017216b1390bb223224642f0899d066eda654904abc3bc3c2a6d90e8120afcb8799504241729541a04ca5506815c32a4ca01f43210904adcae4aecaf7997d0ec12722a502a56d92c11a887ca95a042a54ca012b226e2b440ad9ca590681fe64109040db7e64b043948fc3b0036e5c010e52270fed97804398695506d82c15832a10e01485b0abc1907e4caa506812ac0640cba328057073a31b60b0481ec1ed0087324042902945e8a983729ca0172a941a0421c84201448fe56d90e810d953280400fb0fc06e34e06f07242ea3992c1077076403d14ca8c6c10ca85280773faea810e10fdc878043214ca010fe0078c03b7294100dca82040cadb98a046f41a06ec1a43c07f83c7d90c8641643210907657992c107521080614a506c10cb8528048729f6e56810fd952b61b043829f654a810dc87280429c84201872961b040da7e65b05c74369cca010bb0a8541805000fecb506e17992c10fdca78043fb21e010b5c85e64b0437214a01 0x1dceba8a07236e9281eba43290400094312043250c601345eb727992c10a21702ff519320a04037000dca8404dc47abf990ca4187cb94a048b460a943180402b1a8cb94a042a1d4601943b62b05d650c681007acac4010c40c12b1941b60b04494010c84c100321070401cc85410074215040250854107016a2c032ea0012a400ba837041d0a842a1d4a01a32b61b046d018b990c86410e50e60a52108045b8ba06980294c9810e21b2a5cb43a043f7296011b11a71a81a900032a18810ca8758042e402a1d841287906f46acba82acc9001d4c5811e82ff0611b71b8951b60b04332e33033207f07e0ac2ee2ea2ab754b60b0400ca9518049e84ff6a7952c1009754107950c42412a5004f8ae07a44fc9d90aa506810f487a942a044fc9a89b0a16e3250fddcae64b04329d0e011b026e0b00b12a21780a12a00a075a964a0432e9ca010ca752806e9f992c12029070fdc8580617290a8100bf858cc8216a50a812dd52582c1139203949c09b86a468c6886ccad05ac29c2a05bc21484201752941b0432dd4a010dc752806dd7992c1dcfeb7a04006f0dca758041bc4d01c0b88ab800075416049b421d4420110abc1b4c06c35006b38988f263021d658ac1))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x48d5722da93b62b0580da931804522a1f92fe0003a990c13af23ca65e64b043e8ddc7d81b832950e010dc731804b3600702763a6073006431307a98c4241148b08acf8656e992810cb871804a801a49fda0cb531804b900ba9e64b045849f89f03614c6011edd8eba5a0478c000cb870049b21f2996813e13b5edca60904881cf290a8187cba5a05086982c1a54b62b047b403683753352351fc3af1fb32c36700d84a9976cdd09a40ed94329042850ca582c133200da94604032e5101003210004cecd2a03912ff0cb431804db41dd12e4262339a43b62b0510da954805153a9884241590ee98a81d8eba4a047baea7996c11ee00036a59c10760043215041d90c6013300c7431804bbc9d03610c6010a74318045e09abb590ca4133f485e41d50c60100c7544048ccad0ad48c8ca0ca4afb71f996c12332b5879621a061e50c681db9e65b04c9c03721c012300671e4a7db94a06a32d52810fed878044bc78c5db63ae52813ac3adeb9f65b07f988424187a954a0550f98ac1173176ba8e54b044a001af0087544061ee992811bf1b2a95d64b046c9706f127a87b64b061ea59281edba96904f37c00dca97041c49ba94329061f2a528100ca944047d43290c601 0x4025d08c13fc58d150a09e8f88246322b076009e09f81f1950842412a307c087421804fd0a90fd4dd000095423047949ecb30036a5501421b60b04b2fe00dca5604bc03714c6012e2222dcbf64b048e94f2d0a81000108408122000542150488061bc87da95a0436a54e0164394361cc6012f4220529641a04b986f0ae4ff01e1b006c61e550a811e7006fbf9950641a9cb54a04f8004650621251271280c5e90945f0fc4ec45fc9e078c9dc688f9ba99442410109418580663f42a10673bd0b433c1b90c7c5c2be0cb87380401f11f21f31e5540190c8c12ae431610b07a98c864144e8c2ccfa42d8927127042606785ba64a0432e54a0128b38b80ac47883fae1e01435fea610907aa7d92c1952a61b06e3aa56810068c18cb8036a54a012bd1e916a16d92c10d854380432150e0110ad8a9c6e06dc00feba88042eca947cb63ae56813e27407c5f0aa90806a49806b09845d45ec02a83e33721a823f17b1ab26017417a00b80a9c8a4dc43e1cc6011a6179106a45efa990424117b3e087fe65a048ec5bc8f05c05d80e43210904c86582c10da9328045a88e08dce84f88f8401e81eb1ec70f9831d50e0114adc9f8880fa4da0a8c7fc8a089ba9950a413f4234) (cond (Nat.blt j 8) 0x137224cb8cb43432651b04322b47722c4790b747b00dd12bc80f027726900eb8d98eb05e65d6992c14ed4a84c361d0e0122043d1ff1fe212a4037214811f80704efd8ea97a042f0006743f0682284694703322600a737b3ac4ad3613a74a41203642be390e8dbc2a0021cc981270009721106a4ad86c11c7e47e00214c98185da92a052841a47c763ae5e81d8eca7a04d872a7992c127006d00369d4a011f4a75b64b0773ae9e8100321d0e0136216817000010c85c112d43c3a13791631643222f52f600dba91048bc36a54601150cad82c10c5ec5db236e528133c005b45e82fc7c02f85c000fd00b431207b72d0a410f9cbda94a051aea52cc6c100b94230519c0250c401759421a042dc7a2a4ed0ac116700ced08508909072e72e6090c51d03b001ba2f3091b51a528cda11bccccbf403682604a82fc0cb751805cee98a81759621a043c80a97b62b04fe4036a5d0142b4224292eb1f906033436533e46636023a43d0b92ef0c5321804bd50f803150d012b82f0dc5e64b05e00dc8500763ae9e810fed8580401b926a26b0bf3f33f50be32c163164145abb72a1241277a8b643a0403f7290140bc00740372e9410dca988052849c4ac928ea1ed96c12a93ea (cond (Nat.blt j 9) 0x54889f16893bf71b952c10a974280522f94543295ea3190e810019002dd50410b7edcb54904b06a655c51911994c9d82c13243129c2a5d060100a9756055dc01cc40c10a95318055e11f8bdd5e94aa5c68157b0cba52804b9e96d90e814380da5328050e4027d0a9752805097b6a5da41610a8be60a5d0681694c6d82c10a821080402a4c881a8cb53a0402a0c981001b52e802a5d841313dd4841ed59c9c4b37c64ded3fc03a9914113fea4310904c9d90681527641a053f09bd4f1d6e90e8153d53453e532641b07a9bd52c1525f54310907fa9952415220062a4244ec03f43ac3f21200654ef6150dd8ac1975b64b0436a5d60128dbaa5ed92c100ba97507aea5da412cc329741a041c14b88fc4cd4c0ca9cb43a044882e0a8cdfcaece237eb7f64b05d4ad86c1d9eb75a040edcba4904d8c02e9d00197ba64a05494325d0e01859742a048dd4908d54994a5d06815260f10f3ea7f64b044d1d4a986c10d954380767a9d681008e12908e52983911cd2a0ce8ce400cb97180432e5ca014644654bd4664680cb73180401d0c5814a81690fda98804036a608100da984072f6a5a810fed9880436a10e012f00783290da87580583a24681b906846946b13a2bf1ba 0x15a009743180401d0c4810ec0a975180432a5d60152eedca949054a401d4c8414640c58851ea1718ec13a82b3008fd6b00372d1415af517320a07b710ca412b10a85108057fea1710ec15fc012814c12b55fd6a92edf5633a23a15c036ea0013eb5cb913d16a0294c86014273bf83cb42a052f4685d52d8ac1753b62b052b42a1d4e014ab276742b60b045e402303b5324210a04010c80c10043205050c9d82c122946412e2360043101055c94e95c1d0ad86c12aa942b61b0428508908d09002ea5dc106743747d431650b043bd5e7b71942416c2b152002a611814a80feda3804b36e36d00dba32040372948100ca843068cad82c12ad5712ac2ab3720ae3a34a85740192c1982a5d4e01412892a13c90c8edc2ad0f10ec3b8cf65cad86c114b98aa216a5ca81a5d972a0508c3fb696013ae3b03af00dad4aa506810a637b0dca528055aca911fd1f8d836badd6810019802a5d14133d859743a042a11ecaf028400d975280418403b65d41d97e64b041835d7992c10604f9062a8d752a0402be08754080421d50a015280a52bd005420104025508415280ca9428043ea50e014bd5a65ea5ff9ac15d3c0b9d9a8d942a0767995281010c14c54ecba02d4aac5520)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x55c4ce4cd54953b14c93a18bc3bd585694365cc6015b04755721694e4528dceb75a0538462294bf22722b001a81ac02590c016286320af6205e85fe0fd0fe142f002a5d5015a406b0ff56252c06a56c2a41225604bc56e53b642a04fdd08148d4e42a50860147c004984f5780ff81fd4f47d0da82894a54bd9994b98c82955c81ac054bd57c93858d58ed5f0234c1252bf5bf5f507e3c7cd0571015f2a5ed96c15c21d4820157d66f521960b05486d82c10f8317650a042a55c569429179c2a50c2015e857e32943cb52a0773ae52810dc43080400a9754804325d52010f863f3f066166c2fd5f9117853bd7a10edd4ad82c1563839752a04052157ca8cb74a055f4007eda94329056b850cb754804321d52015bd5645b75b84fc538a9db74a04012212330da021d486010075427043ac01d5094100b754504cb9d52d86c1215410a04015084810074325043f6a5ed8ec15b91730a208f8dd0139c86245f000b07643080401d90c015bf5e90665b75b514c85d82c10a973280401d4c9810be4e13b64f5011c032f24f41ab65a5294e606f4e50f4720e5d0a8100ecc2ed3b42c41b495364fe537642a0494ff62c4b662e007a8edfb718ca414139a1650c6814e1 0x402e1d4c100b9755041cc94ac30700a96440428d8c002a5d1016275b62fc56a6622e110cc55dc035951416735a45205a54af62c46a63c3335354aea87d65b052d16e93c52b16f52ac3b13bc9b189d3916d96ec053b6784256a65eb185a115b45b1537216f094686bb0096bb39af909001950cc10c046b0ae6750af0128c2a4c8601953b62b0495675356726a05e51622d6b96ad4c64cad82c15b5a8cb93a05181acc05724801d0c8c163e5ed0720ca87480432a5d2015bb36b43c4b35bf36f6b45e06b66256b86265e46b9daeb94a057c57c006386ae55695ac4db4da58854e58c5598ac198c48d3c15d4c8d4952a938844a543a4a46b787a953a05ad19dd6956e0c5d502815004a35ab4a40ba47c23a47b651e94e91e56916d96e8006c685c85cd443c0c4f85d50d80261d0410696266330fa5345614f057463e0b90ba4a05665a95650a20bc003b940aa5756af115f81cc02dd4d4100b954505599680d956d4d856c54c53d000d5c01951c58bda942ccc36436053053d4f363a0fa56c5b047ca5d973a051f03b91f4037726e5d0ca415625bd00cb7420558d5880321d18156385a974a057a8e9832ea16014e9eba8769050991e7fae5da41018959ec02e5d1c1) (cond (Nat.blt j 13) 0x43995ad5a9ca8273172f22b45cdc2a5c9000dcc5be47e00308a5cb5cbc26b31fb0c06b41f56a156856772f6eb1f40001d950011d5985ad1e14f8cd0c65d028153ca74b60b045810bd4e5d0a815792e42b247da9cb75a04c6550281422014fdc9db8c7b857256f0124531640b047017f9ca87c9aa94f9aa14f47c001d508c16e010485787fa990a415fe7230c9731805c85bfc0097531805be56f801908141317640a05ced90a8122100f8d2c0bf11b0bf43cdae8bf9ae519dbe54d5bed4d1bf1adba9bd0ec1321640b042e98ca0100cf53884b84c44c8d9d81336a46a21d6d10c5902c11360d4c02adbec36a5ca016f863e278014b5b91b940195008100a65450406b06f60a652b52a6ae6e22ef1b36af6ef6f16f21b71b91b86ba014bd4c14c503364bb12812712a12b333238360450ad2f44b199530a54a73b612e6f34ab6f66f82f543a09abc3a4546d43d5f067100d916a8bf556a75345b96703676295695ef00feb65051aff98c4241327541a0432dcca015e800b9737064c6d82c115395bd56c92ab6a798ec14e30ca9528059913853992e53811a8fa9caa4c68146b012e58d92e0c4b70a8732804029cc9015664a14a0872941b0406c0261d4413fb4ac4ad (cond (Nat.blt j 14) 0x15e35e22a24310ba640804672873766b00cb74404fb8fc8fc6165886816670054323049c05b05946e5e8c29de95e981cd9e1dbd4c5882c101b85bdd1a18f90c5882c11e272f1f627c6f972d5ec7a07a27a377467572a0ba6518059d9798a89c89dececd9c401bf27026ea97b61b04be83e8d62d6bd6f34645f463a006431505cac7c89e1bd5cd9ca57a1df1bc56c1df8019505c127e2bd106c480ca7538059e57b0025cc4013243a326d01dd59a843235ea52647f26da74b62b049b81c43654c601009a41c0dfccc96a01bc6b4066f4714a90e4d9eb73a04cc0364c86014e837b06e37c00f99bcd8da9d2d8ec149ba4036a51010094323050e5d4a816b33763b73773bbdceba4a04024c40c1319720a04bb83710c601a91b60b069cad82c185da91a050f2dca8143ca72a0589c02dc80c15b523066fedcb20904bb44aceb6a572cac1124319520a04000ba94506a72dd2813a72e83f05af00ca74404066c975b63b054a94ac55760f17610680da974805a919a5a9a5d2d86c17272bd0087536040edcba29055c1ca0efc19ba994ca410765408065ed94e810dad1b8db8bfa994a416667344dccdcc403f71726bb00e884a02fdb996cdbc1af9aa15edbf9cd830724fe 0x4036a55814c36950e01079a5cb74a050b763b296811bbeca9769056f8eec00f36633ba094210805a816f1509d86c183ca72a046d9cd003720c8195ca74a041c037254e014245400dc974804032a5c41240325c90100dca9604c0c92108056c55e4cf46b4f820f6a4a8167e381a037214e013fc85ca74a04fdc006084182a7ff67100c9754050f25c68153c971a040329d18100ca7560432550e010fdc438043f714e0142556d0acdceba5a04ecd1810da54ed86c10ca43080773ae568117d3ed3e93eb5b236a56810642cc018b0032e9dc13bd60af5fbdd72dd281085430804f98f94032dd50100c8756040190c0c1437610a050dd882816eb73919fac3f720e017e809a4342c9016437210a060f25ca8123101fc5f9d28bfaa5da4139adcecf6d7992c185ba62a0552e98a8100db534042150860140d4ef83ba62a05b94036e0c013ee0fed83804ea763aa56813ac0068825d50e0117a0ca754805eddee5ee829ffa988641760743a62b05d6e98a816ea068178ea7f65b05ca820c84201d9ea74a0652e98a81421760b0436508601020c6582c10cb831804abfb6e5da4100b987604036e608100db98404ad02e8ac0ac8accad56909a02cc2bc1e59981b43a89d8a))) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x1753a62b0425d086011aef64210905d94ec9394ed436550a0100e84eb1bb5bb007742342a406185dd4bb50c9d86c1437621a0432dd0201232273644ac014c85016f842b053210804014c40810085434050a43ec018840c14f47700c8510806165086810d6c9fd9dbc3210860114d6e05396e13770018b1562528425d94e62b050953a509c3690860115af9af418a584ba62a043c82fd1c477f8d8ea94a0650e986c100dc0fedaca165c86817f675586932dca81183610860184cb72a06a12d8ac10dc8438054b004f94e52214e16250dca4380406660cb85380436a14e01085310804289ab8accd903d8fbc5ac823b0bb0097542048cd2f01871a95b62b04187211fa44d1f95a90fede99b897f82e9eb69d6d8ac1d9eb74a048c83842f43800121439521a04d88016233823b07d0065437041f9db01b01877fe6532904d0bb101869066dc9e65b057d81c07c96f9b910941a01d1cc01d82acb54c972a04034199cb82a4412a67a3f1539421a0599dbdd1cc02ea55c14a401ef0b439721a04b35c86d82c100dc95605532dca810dc54380400ac0972108069cad86c150183b00dc98405a72206d43131ecc036a50814fd0095432050e48428100d95450402e551c136f 0x419300785ec064bc02ea5c81060e818a0060ddced9f41836063d9deddf018bb00c753404e060cc18a75a04b5062a4371c4201879421a0418a800c871204027f1ea2b973e73d063d48cc1d950a011019240648c19213fd062c90dd48681ea652190400651ee4ae062bc18c18ad00980fb01b818ac2a95e1061d81b49e8dccfe425d0c2010a90ab063f00190c141063f419285b9062d5473733c3ed72fa94b61b04186f761061f4a75fcc300543250418264a84bd4a94a41a376b62000187e43a0d2a02d06892d57fd9b9da8255086014a232c1f200cd52a81907c12cd9b0fdc24a17686a417d3eb24fb401f0a9cb42a057c436a48601219540a0400e43302ef160432b61b05a998b8187643208e1ea063b45dd2b4b85d899991ed984f913d40063a1fa1d4ed86c1092ad9dc7a4f951e4f8d9f00539741a040254c4c1061e2a4ed86c1329410a053b803e1723063acf88a0762108044c921272e55f81363f7fea6519042e994a01061bff99486416220619c186a063814c9d86c17bc0cb5328050c9842c153ba61a052c00003210105edc7127097542804446d74b652a0471ac5280619950d886c1011a5085942c10618c18ad00d9018b4537621a04489d2e98a810f7) (cond (Nat.blt j 18) 0x40065fc6d84d860018ec6300c875180549c07b534197c2418a6062a051e906f06c7b15626244bf08743080418e97c6c9cd81ee0f254a81064884c79950c24101299ad1cca586c1064a818ff7ea53b0873208050c9442c100193d2a358b0a3664063a4192c7b97b212b17a5a4060914ca586c10ce3dc84196ac8db95a05dddbfc00600fe73d064ade959ed7e418bf4b400197b065c58b3fa98ca411b8db8e64b0419266e80ec5b90b708421080432d0c2013c193527b7b1063b4186c1a9542b61b04d432961b05bf818e15391190f7736975a63b04183f77d00db850057c13a91e91f00853961b05d4e586c10f0065814c0196253a063a4193e0cb87080432e1ca0100db870061e5842815205e052f5711a67f1953a61b0400b349fe1dd0193a525064f019380638c0064061a10d4842810075421056947186a4f305f9dc5c00db8320548418e3064d05ffd95086410d8752807aa7d96c146c011959cc1c018bf025ce98ac12118d9c41ba5e995281015061887e09d81d4c420113c4ed1dba431f82e776c76b0648d2063860e594a8142b17e064bd0fc193106a064c80064d81f8193520183e973b61b05a8c1cc842010873108059a418bf0000c840c12002e5d141 (cond (Nat.blt j 19) 0x1065c41920060b02c1ce50868100d99ff4197c0d875380421d4c201536539210a055d94b48e47c806611803aea541627067f4196a062a5ad5fe0197772675cb94a05c98371d4e0100193e533061999e8186b6a2feba9690406b50a5832961b043f1af5e841dd0ca986c10658419630da83280419a3060c1eb43c17fdf94196c063ac284b09cfc306195a981867777016a0197c7670be075120117b43fc05a457a07747d14186c0bd0d8732804025cc4410655a10fc568066f95a428e176a4e8117300186900dc87205ec198c2cc1fe94ed86c10d85328057e000678559d9e5b9403250d0132c941a04324c42010fdc328043c97824cad86c1dceb93a0418375b30feba7806a0ed86c15c320c42010acc8da93a061f290e817630018bf0638150e986c1063817f432e95201162a95b61b042548420100975110694ad86c108199bac19260648801fb0a107e7e300652170436a1ce010a018193f063fe9ed952814ee4bd441922063e50e5442811724e21a71ee52b5f76f2066d419aa1e100dca91060f2a4a81039950c641062e819275f3a7cb54a0480dc87380419264b6286107a12fd4958969ced86c172f0dca73804017517e83ca52a052e1e805a14a418f7562 0x1067cc18b62b00818a12295e11e47a80019e585da94a05cbd7bdca95fd7ed7b8bd40060e41871061d8187a01efc7e819fd13f0f64c187442300b5425040069a57bc387b72a1a412027bc1f7067e89b84f07fd03c063a3fe1419b57bc31dc419eb4324818735f900943250419fe6fe75cb42a0617250e81062f47c5694481691801699fc1bd49c1bb58e5ce98dc182f0ca8538044c43f402c719691fb9a26e0c74218058da15258ac1061a4182c00c87500438818b75b0c7da94a04186f0019aa15d9807af1ea6a8067b79948424112e739521a0405f37ad066f0187f2791461ad061a9dc56a80421960b0418620da9428059a401ee2750619a172a5281005a82dc186c067b802ea5cc100ba6130402e988c15ab77607b067e001950c010611a227b1217fd0639c18631bb068a4369d4e015f30a2121065f12068b4294b10197b2640a6565097a1e899600953a62b05dfd9e12064c419a220183d1fc015b40321cc81221d258ac10fdc73805fd01d08420162b67ec7da95a0799508641778064a801019710a60c87538061d6586c1001f48dc900ca832056eaa0ed8ac17721ad5f6739541a041fccc16f800689dae3f994c641065f018fb301e08116d802550c0176e))))) (cond (Nat.blt j 30) (cond (Nat.blt j 25) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x428c1a6373973a73e76108186f774065b49a0196c23c001aec77d06a873960b0401cc40010c87108061e5486811b8475063bc1a3436d77f23aa4cb52a04426084cb52a06a12d4ac126176c01c95ce5c85ce898818650028d9942901a2b00600c8753043068b418e8068a4025d0841130663068d81a37010e594a8177526607a77046b068d1cad984340073947d66046a1f533a0795f3068ccf74cb52a04007a6fd068bc1a630688d8f81a271f3263077001a780065427041981ab976a0699818f3068bc19ae06406ae19a5a858fd1949e8369486013c2fc1dc18366e1061c418a306891dbd0e58868172eba9e62b046de486d82c12018b42eb061de172e5281062f43fb216010b9064b321f992c163574cb92a06dd398ac10dc743805ee00b54e62b05532e4a81dcfeb5a049840289061ac186c63916e6fe13a2a922ba8cb95a042062a0181af19cdad0006862f1e9241a6972d0a81109ea172d0a810d85218049a19cd6dc18f6623060980063cdcd018f506094063e0ed0f50a9016916e40201858a078832e50a0106100b4325069f2d0a8187cb42a0418f50d87218045958ac2ac19f543c1a63425f30ac1fe12d0650a15b15b2016ad6b018ec5ad7fc5f9004 0x5bec19a0063a80064e019a8065e8197e065fc19a0001b23062c1eecae8197d06ae819ae329067b4197f06691be419b906b8c19a36ef4ba1dbedeb5bdc47fa538062d86fdfdc294c4201a5c943a040060ec18ec0a75218047ba9f2e56811b9063902f418b101cc60ea50a810cba8380418a400eba850432a10601065bc18ac6bf062fe1ce586c1063a829cc4201017f57f97fd8818872f6a1a816215b41e35f85f9068f01a3d06ad41a6006a883908d9c86582c140192e064b490064213042f818ff6a523f23973d0bf06aac186d0a000a632504506bcc6886b46b89f41aed6bd06bbc3635061fc1aa567f064dc32150a01065f00728065cc5ec1a3a00a6525041a7706ba19f15b0023306b81af47d373aa62811a71bc27a062e46941aa706485881dd59bd7fd88400c1a7f7742a11a96fd06481c906b1d9479c18b8062e457361bb063d81af706bb49a8ceccadea03c9ae89c01a6117f069b49b0036e1c81067adda819f5067fc9a9cd06d00064f59e06f88cdce588681733018ac18757706f97611e3732266337262068f7236a5281943a62b040dcba969042d1980182b0da7218055065b07a56b819ed067b819ef72c27200975210532cc625069d42ec4f419f6) (cond (Nat.blt j 23) 0x56ec18b84bd668061a43ed7cc4075662148c54374583f0006bac02a50d01681bc2a4c8201687ca4f2d0a81120288b419cdc037294e010f70f6441b6c3ea5f596c15fd1c5063fc1b7c099d01f42b8193106badf06ba9bf4006dd41a686fc782a550a01064bc1a690ac217540a04006aeea1f196c106dc57a1be006aa1402f6068066d4183c066dd6b81896d818fb6a1da41018cc88c1ab62f4066d419b3001b6113a061e4463206ad418f506b8419e2064a8187a0fec738045d71d7992c1001b235ac06cfd7e8ac41b6106ad14fea3724e810699401fd0075327049c41b20521760b042a1486010b2a8db75a041aae5f45ae5ea6300689c1a77018b05a9dc17a41a2673a941a058fc1aa206bec32e9ce0106706a92e9f98ac10618803ae9d410a8721804039949410ca721806df995281065a81aa3ba7e65b0419a36e00668429d50a0185a743a0418642be06cb07b4000c9871059c8325d0a0106b85aec197323406abc1a2e062acc2c18fa063ec7f418780c75428047a1e94ae0932b1aa0b35819625c18ff064801921067d81aa353a941a0419210dba538043064ac6737ba5e64b0400648818e9a8cb42a0436a08601001925062c819a200197f066c019a1 (cond (Nat.blt j 24) 0x106dec1aaa063b8006fb018b7a8c975a04ebc628690000a8744054cc02a1d5010a842180419710a854380610ad82c1062c05f8295082013a801af81b2206de839c1b2506884295086013fa0c5421805cdcf808061e819f6067e019ea06cb83063e17b46c5d7250e81178068c01a2e001b250feca88041bbeca5e64b04506eec03294c8136053a961a0401291e0062ec1a2a06bfc1a286f41721aa001b2616d06edc18ba87a962a041afd0c872180400bb3fd0084211045dc19b873e2f8004210304bc55f432dd0a0116513623d06d88192413706cd57ac19e8061c0036e6001067a019e96b4067a81e81af7068b04e09f48d1cf2d0a811419be101ba83bf062c81ba6061820f25068106d841e82a0c420133306680193506ebc1a6f067d81afc06c062ac1bad066941b47f019ac069c1ccc1b666232626e642b001bb00609c1a8928000a98710418e31f800a8734041b18bc1b3506a942bd7e9cbc1aa86a683d972a041a6b3e5065f761f992c15eda5d872a069761ce8107d23937c124781b791a8069dc196b069e520019e206806b9c9b41ae406a801ba3065dd8a8192c6340003b594c11f6a7d92c10698ea759528100fdca70403f729415e406ba1c903f2a6201 0x106032b06d9978d793d948424106d985c41b97bc19ba06d9c1c373a806dc05c0ed0000fedc1041c290709c18e10c94218040250c841757b81a315e71e9341c30067b418f3141b76062c5ec6a1ed8ec100ca873041b3406bf9ecd6ed7c0be41b7306bfc1b7d2f76ffa8c973a041bb306c9c7aca9800a8754804193d141b701b70c196206ed61f25528106998ee000087431041bae2fe07e5b61e606c88a840066ac1a7806ed4de29f210e81849652a044984947d07d81a731bd1f5064f01b672fb06d9078c1b330019ab6b2eda9429041a21381b6106d881b6506e9c6064ea61f992c1dcae98b0419760ca871804032a1c81061bc19a3061801bad37037437c068bc19ec001a2b0699418fa10306ff018a074a962a05e88006da4316101cd4197f06e941a3706ff81a7d061d5fa01afc021f2a4e81061fcb9049c1a29068a8206ff0dfc6dc6e000ca954804196306be01b72001ae6067ec206d8d58418af2e4001aea06fcc19eb06fd81b3e06c8c99c04e0066e1ad81a3006db01aeb00b5427056896d5143f06be40325d481069881a601aa06b8db8c1aac1c1979065f018ed067a5a8019670ca421805fd17b41bef84a962a050aa5828154a962a04cfc21508201))) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x1064881930071e8193500b9427044b01a671e9266366a75cb4b046a4bc018f351801cf17e81b6a06ce9ae59d419327fe069bd4dd08681681abd3fc06aec0635069e08c00150c841008543604fe5906fe402dd09c1429141ab042106ffa1e594e817f833e3ad135063b068a0e58868143b621a041baf0e3069881b62067dc1c6b6ff003b41be8441bae06ed819f606cc01c735f8081bb506bc9ea8183d063a81b7101190a06ae5fd1ea45f4ce8ea41a7f17e063a0d1e21c1bea06dc01b7216e5398ac1b95e62b041bb922c1b168371d52010639019770373ae5e8106ef06f819a81bc4e91b81281000668c0321d4410688018b7066986f139c6e84986d9cea486810018e4063a018e006d9c1a6b1f2060c81b3d06bb4ae81ae927a539621a061e950e81062e818a5062f4187947ada9e62b041870069cc32ea4a0187a921a049a86bc6d804ac06cc01a770699430e8070e81b317e5a87cb4b0418b9067941c62017d11f1bb1ec01b60067909062cc2c08001be306dfc1af73a506df3b5884241062d52a0035949410fd069c81bb306cc57ec33b93ac06ab2e1398ac15b906ab00157bdb9deac1ba1a8db74a0402a10d010710a93b3839721a04fac006cec2f41b63 0x167c070e802e990c152d3e863000032a19c1070cc1c2617a00ca643041bbd0719c1ce662d77a3b1003fb6920172e06ad41c320feda980403b6e941069bc1a6e00dba4204036e948172200dba820436ea620100dca720402e990413d412d341ae306d063dc4070a1a0619cff01bb36fb7194a417b2072ed1d81cb666d060cc1cb80a40ac0738c1c3913346ea8c653a040067d81c692af22948029d51811b806b8c7331edcb529040372d541070d002e548c1edc5429041c3027812a3150e8112b001bba266072e41c6166743e12e839521a044a40069e81ae11bb6e1da417b7124000190c941839642a04182e06eb00076421807b7190a4119aec19e60e827f0a74218057a7cb94a0468cfe419661a4a5d943a05ac13f8ff3b7250a413fe072881924072b4006fc2a1f192c1060b81b7a00b742507b6dd0a4107285bc90f1fe41c83e402a14d01a85c64b045812f5abc073206d901c7e62c301be2070ec1bea06b892f0606bb818297be7ad1b236f06fa41ab41b306ad418fd0621f76971f3479070d1eb9ff4306bac19a05230a87fc07288ab5d32a4a81066b87dc006b9e16a486811681ef187cc03729d811f40002a1d0c1064821eea5281da7e64b04a901af7) (cond (Nat.blt j 28) 0x1681875081b620739018c97c8cc1c6f074b41cbd070892d41bff0c006d801d286262320739007f67f506ce10b406a0081b3e181b3f074a9fcc00738019ac0749588c06ea06cb401d50d812e43f10b74c1cb52fb066a61e5d52810a2066ac19ac0649c9d0f985101c68081cbd073e830639c1d2206e8d8808b0006ce5b06ce9722b06cc81ba23283f4001cf806394193706e848e01bbc001bf7073bd4a19062e4fcc07b4081bf63f506cac19a0074a52b01c7c06cb0b901caf074a0fc41d262e5074901d21001c631448c20749c1b2b071f41d280b7066dcc0748c0074901d22066a81c71141aa82700fdba8804a0659019a6071e41b344e106ccc1b2853900cb954041bf90018a8320065ecfb01d24072a81c770019a6071b41aa41266a5066e419b3da9fe6b076e7f9ac100fda84061f6e52810fd8738042071c418e807290e841b20001b7c073f418e712406fec006d8c187e060ccf9002dd08c1432060f182c77f27f3070d8ca48edce590681226225a64b61b041b2606c9c1aff422103ec2073d81b3d073d019f20fa001cf7065b81fc03990941001c611f5678019cc1be3066adf8c1cec0739de801ce907180206c8c1b22073a97a0edc1ca60002ea59c1 (cond (Nat.blt j 29) 0x41d25edc9549041ba000cb956050801c7107d2cc0002ea1c0100ba8720402ea5d8100ba7550419aa201aea0ca8738041b641751760fca878053c01bec879321a051901af64e316f06fcc1a2506fd01ce8065d41cfb87b543a041b76edb542904fdb2bf6d681072002c01b2bedca859045b46a261f996c13be001b76777068e469002a1d4810b60f34ee2604b6073d9db92e8380032e5181344dc19fc081b26068d02f49801a22001baf06bc83f29d60106acafdb8a04006dc87d4036a60010619c1866641b28060981b6f3419aa7f206dcc1d3e068e81b76141bae063a4187e42f070d418e6072a41ca2073ec1caa16227306e895f04075901a6500ca85204ca216a592810758000758c4066e81b803300b80678419e2066fcbe01b7006dc419e378507588306dfe643190419b8073ac1bb84e342a0e826e77f071f41822001ced0cb4218042e8012b074cc1d3c074e9ce01be47ff102c84e85e81ca975ca94a05b8019f406eac19eec7db94a05d0018a24ea069a52940201d2f074b418291c206da1006da41d347fd001a019b606fac0299094162c073881baf065dc3faa62014b942026447400eba90041c720749fae5d52410018b70708c1c702898001018b6 0x41c3f071e8ba00068ad80779c27f1063a41ab31fe07c16e06ee15a54c41d717e90a76375351e4068f87945e01af2139001ba706ea12a81be5691d8df41bea566074f01b7c0779c036a1c01068e4c477067ac19a0067ca1e588281068c81c3beda6209041a3a0a317f201b3606ec41bb81019ad072e019e433754ba92a0419f51f300eb8550419ec3e80668c0072fd50e98ac10ba954804e00cba95041b3b06ea00081cbc281a2f1a11f4007d01d6233306ef80061b87e65b061eea568106227b067ac806e983e0032a1c0142b0dca7180402a1cc81a7b621a041a2b087b41d3b32c06edc0072c81cb3072f01cb40689818b41eb06e901a2906db01c2306dbd4bf21398ac1001ba606cc819b2072c01cba072c86e41a2706e94007694191b9a1d6582c106dc01b710cb7508051c81bad00a7544050f4d914b4351300ba9740566e4066fc1baf743cd706de86b1a1b606cb8ff02c40066c41966066e11ec1c2206cb43fc1841b45dc1a3c0c02ea610106dd819bd6c1afd58d0036ea1e0106dcc1bbcedcba59041bb500cba970429c02ea58010aa0fdb878042901cf800db853043f6a1e010ba543804036a15c1eda542904006da93e419b14ed06ff41bfe073c8197f)))) (cond (Nat.blt j 35) (cond (Nat.blt j 32) (cond (Nat.blt j 31) 0x1063c9db8ddc18f1078a4ef0017a076e01ca5073e92b81821072a81dff075a81e28063bc9063c55c4325c8601070f04f485d942812b5077c40062dc31770a96428045d41ca106bad2a81e28072981e260788c0272480078a05062d01e20089c51005cc1db1071f81cf34a77fa141ca3061941cac0758c18e897b642a041e210a972180419a72ae073d41e272ad0789800648419220648cf9419242f3062e0c170076b81c7b073c1291fdd4e590a81071fc1df3066cc1d3f077f5d6d90a81153f53d42070c5eb0863e06bc80070bc1df71818be077d41de7530097521805485902c103d508424133b070b01c2b077cc2e990a01062dc0a9b642a041b634fb4fc029908424106fe54e439cbe01da50709c1da2071bcb98cd8edc1d6057a07390dd93cc1c32075b832d50a012c186914197506de01c680819a7066fdb91e8c18ba7b7062e41cfb3a8076b46b0ff0006cfce840261504106ba41def008754104390006494032a50c1233081b3b4f10019a1066e5af9df418b400c974105ec018b2ec7f64b04e801da50ec753804072306f9dddd7b01de7065f4de004360da8728041c62879642a041c7c2ea004e04e428c8f01afe075c4edc4e8029d91010818e6432 0x156a070996981d6a076881da11018ae076f28f65ca8123c062d02a10c2016a2001e740719212a54a81065cc0821960b056994ec1d8c820106007498183b060d90dd90a81077c81dae074996d01d206b3076adaf4db9ae04c01ca20fdb988041ca3501e6d06b904b5d0f98ac132c0778917a67b57f20959c192c060a08b80581d60064b0182e7ef079a8f2271caa1a87697992c17e407495f94036a140106780206088196a2a1070e88b9f981c22072e4edd7942e0006eec1cabba8e74b057881b6006fa01c3b5e05e4feb94290403fc071a0ee47bc9f979c1d291952a5ca81069dc02e5c9410cba53804eb94ea48681001a6162107485ef41bf93b62a15f600eca550715398ac100187f06f881be1061dc1d215ff27627a3f40002a61d810639c78c187d06f801bbf063edff81875073fd7f49d09e0fc80078bc8981e2d06badd8b6dff9ac1075a027ee063e4326c7a206ef818e5001d3c075914b0fd000075432041bf8063ddfe49ac9a72b6dd681a87fe6b041e30068d43ea10e012642626695a285c974a07236dd28106cc00076c85901a19d4fc019b727b3b1076c09078941e23063fc6064b0192e3f133100a9741042601c3032f077846c81c3d070f81d77) (cond (Nat.blt j 33) 0x41e3f55687b72996410ca6438040079f5b5807a8065fcd161e5d0e815a60018a8437632a041b81d6d3bb001e3c0648c025d0c81063ac1e25062a9bec6141ce8079a96cc7a42069d8894ee40065d81bf9078e01ab05e3076914ca506c15e80699c1ea707080187b09541080400738c1eab202e81e675ac00196b73b641a05ef805f5065d47881ab107593a99086410738003f99141078e87f41a2d07a998c9bcbb7299241065b3fa990641fe432190432994e01537641a041965079900061981d5b9801d50d010075422041d76078a95b1a9c1827068e02060c81cb7072d81e7e079b8196500192357456d00ba9470478c0530561075eb72fd96c100010c84411f10542108051c599d4a81e620a32108055a10dd1bbb6e10a41279072a4bb0197f085b81cae078c01ca61af1ab005078f0adc1a696a4072881cfe077d13c01d730c1de41b5070886e01d6200b75470418a5074d41df606ec819fc001928079f41c6e079ec197d42684a972a041df4072dc1e30075a818ba079cdaa40064e81d79060d81d7b081db7076e93d41baf533076f81c2a5aa06fb41bfe241e7b01b8c1d68072b8406494182306ff6125d4a81a84c62b041960114c00079b8182a074b81d7a (cond (Nat.blt j 34) 0x107ad96813a4762b071b41828101ce2074eda071a41ab001706f3ff13422b06007ac41ea9075d8032988c1074b1a8179c1d2d067841c3f5f807be1ffc19e0069bc1af607ad139c55c1826081ce0074e53c93f81eea0719c1e6106ab9ca81a13fdd801a2b56c001e76069f01aea0d5f14ac3e1cca0157c06aac1af0627071953b81c3e06abc066473d4e74e53220373990e8106e981b2253253c941a054bc0314c8817394ea001ef6074064a13067b819ef078c81eab1ca0699c036a5d8197a742a07b65cca41d97e43b0769ff92c15b9065017ac220180fc06fc7f0182f073fc1e380041260065423052bd6841e36241cfd001eab069107841e665b10c8e402590801123075a01d634ad57f4fa1c1a7b073ec1c355e6069fd3e01aa2077841e6200311b3eb1ba1f7074941d62073e97941e61469077801ce56ea069ec1c34073a53dc0072b01d25073cc19ec141cf9079ec1c331fa069e84006432107f99086413e81f44ee074fc1e7e5e206bc54e81eb44b14e649ca802330e5079f41eb3001cf407af3fa98c64107aa5f8d6b86d07b43a9801cbc186306dec1e30086066947066980077881b21742481ebe006062cd6adc901bf33c1e2a073c41cf0068fc1eb8 0x480a85308046537210a04197f007a94d81bbe76b069dc1ea2001925079f9a8c4a401d084c1079e9a99dfc2f81cff7a7065f01d21a3c972a05dac3f728e01767073801ce3079f819e74ef00c87540418b406c9400b80b95296ff5e206b993c149cab43250420106c8dcf83079e048c1e7575c974a05d91cfdd8c1e7a001a25071ac1a6e078941e7a079e41ca9072e81f346b2365eda9419041f3184ca92a041e7feda921905bc000eda988041a2d068b81a2f068c01d81a31432068c819e507acdc07c981aac07c915f92fc1a20202c0a802c54856e81abe07bc93a13fc1e206690854108041a685ab079b01ee53c1e733372266ac66e76eeda6219047e425e8072ec1ea8070fc0623ea95219072769968184c952a0400d894206207a42a23607af01869074e01e72074e4027578581c076813a81ca307c901e71068881e65074e01c62076941d375a907a996a81ae2001ee6289d1d27513f07ac81d7f4e976a5bb13e6aa5f1075241d37074d84b41afb101ea10754108041ef5ea654190400739c3079841eb87e106798c9d0428107bd41df0063dc007adc1d7f07ae168c1eb9754961b041eee325410a04022f0678c1c615fa4e707be81821067881a7106be01d7c))) (cond (Nat.blt j 38) (cond (Nat.blt j 36) 0x107be5cbc1e7877e62e0c1d2ba87cb5b041d3d062d01d694a04a1001d2507dfc1e3f071e81d7607bb003290d810ca5428041f7b075cc4d8f8ccaa58681078a41a270ca3208041e22380078941df3665062b97f0321cca015aa07afc1cff07de7b6a4c64107dd8e841cbf07b941f7b076a81995b01b2d6a5072f00074ec1c6d0cb94b981f23077c1eec1d59883981b6ced6410904406fd8c07ad01f2d201df40039fb5908641a97d64b041bf3241eb107ca876216795f407afc5070e81f22076a02073f41eb9070f8197f070f58991a40070fc1cf807dc81c60071841e32076e41d3e07afc329cca0163c07dbdcea58681001dfa077a01f270628d7c41f3d07ad54ca582c107db81df607db006b87b1077f55bc197956307acc1eb2073cc1f6d77b56683a962a041f6a077d16f15bdc01edc1829068b818ec068ec1f3e37a0659c19a0075ec1dbb101df607bdc1f6907dad33a10a8532804c532741b04c0ec066a90002105e4196506fdc1f68401c2f37e6b30eb074b8f2819a92c0630079b031cc4201630076c41c2d076d000098731041ef915ccad86c1070a81cee078901db1079d0cb1d0681068b15f773adce8101aade9038c1d26065ad0f10f44073a81e26 (cond (Nat.blt j 37) 0x41fe026d076fc407f8fb6a54a4107ad01f3557e07da41f3eed65219041af863b077b90f41f23077bc1f2b7ec77d62e06bb403e707107eec1dba001f22073ccec81f66073b98b81d6a070b9da81d6e0759990a400182707b841df2075a41967075b4213e6a507b801fb63e707eec28c1c7e0c0721073b41aab07edc058281d9c19fa07cbc1fb6a8b654a041aa91677e8001f77edc6549042801ec1f3a06a9c19ea0602ac073dc1f3106ec801d5098167b00a7654041d621c1820061c81935077ac1c6d069e45071dd1841d3e075c427f8137490016f9ae42071e81e2c06cbc1f690639c1eb10c18bf0b25a4073dc1c22001f61077b81d7b070852cd68d9ec0325cc81001d3607ec0267a07d941f66071dc1e70079c41efd076980076ec1eb423c07ea81dac07eb4006aa01aa907bb0d6f97f21316782fd675076e9b6a506dac1f7e2fa076f81dbf31eac1c2e281df51c8ec1dab06cbc1fac070c4ab0edc1e3657d0c873080402594c01063c55f401d4c08106feb1f6e5681fe6530904ab0007bb81d325383a8072fc7d82a190e013a60fca738041c392612a9001b41d62a3c952a051f81d3601cc48a55dc1ea0018c1aa188c1eee241c6907cc41dbe076dc032d0c81 0x41d2b62b7370a0a20ea54a81076d81f27078801f2507dfc0a83c62b041f6800a8730041d38068b59b59dc1fab079b81d33077941e3d076bc1f790c5fc1d6207bf93ec1dae076cc1eaea3d952a041df3068e8007c801f2107ca81f2207de19cc1e70079c41c77001da547f0f235da418626e807ab8db5b941e2a07fc05c04e41dfd06eec1ebe0c032a61013fd390001ce9075c4aa41cebda8e64b041e62073dc18771c032a5881069c4025084c10e9669101ffceda951905ca802548401001e7e420064ec1ef76af078981e275fe5767e1077c8ffc18315f706cb4af01d2006db97f57fc1d21009c81ff307ba82a594e0107cf5cea58a81077c01cf07a04b107db81cf323726501a817f59cc1f3e34032ea401dcafe9b0772bee6c107fb45b3fa61da4100fb943047981e783ed00fe9470449c1d770ca8328045841e20dbae64b052f2ea390ec1cadb97a0498c1e21ea58e810786b2001f330b407a9b6a7f92c1072b04ec1e3eda9e43b05abd9981d2b1336f1074cc007ee81fb8341aa507b90197a07b98907c841f2207c944072859c41cf6073ddd0a586c107cb81f2b07db01cf80a87428041df807c9c1f2b07f841f2e07efc00609058daa9a9c1dec6ab141d66)) (cond (Nat.blt j 39) 0x16e4068c8025cc881edb7319041aee06c9419ec07ea01de606aacdf1f90b101b22075cdb8c19fe0a9751b60b050a60e5d46814b000187b0c1dac081da82801a90a0f41a2214000ed643041fe9078ad2b20e5d068107eec31a60a0e819ffa9db75a040072dc4001bf95b00095321043b00060d4c076844d800f007ab14cc5e43b41cfa53407f881ef4077f01dfd077f81ef3078981dff07e819801e29078901e23001f7007dc41fe900cb970041f7307050a6bf63c7376b207df4207ddc1d68065941fbb07aa94c41d64073e01dbc53207ee81fe0079b41dfa07aac1e2236f52563e077f01df4078901e256f707af9b8c1eb80e86b6001db6078801e75081ea9077f01cf707bc006fa6b10b717e739651a04307cbc1d616b107cc41d6d073fc283107dfdcea5468107dfc1de6001fec1aa081cf3167075ec1fb812a07e9c4a01e2806f9040a0bd2d8007bac1e67079b8282e7af0a0b1af81ffd081def067c41ff96b012d07ac81ce807ae13a01f7d077900075ac1fa5077881e260778e552d86c14e6125073980773061b06adbc81dee07ae0dddbbc1e3416306f95ac91dc1b2a181dae0dca838041cb907b9d48e0e9d0a817fb67a068ecead5d4e9c0215098162c (cond (Nat.blt j 40) 0x41abd001ef307bd01a210018a214077d06d881fa20054213041a3d7b106da81ff7068e01cf46f207eb41fac06e88029d0981079c41e3306ae01abf22c00283d1fb67b07ae41f7a07fa41ff5077a01e2a07ca81ab20a95308041eed061c43069bc025d500106abc1a6007ce01f614b6007ac1ae9081ab4079b5b99ff43ec1f6007fd5e881b3d06ae8000dca32041e489a8f250a81078a41ab8074981e2513a0dc9738065d718ac106ad407bb72267f77a07fe01fe006aa4189cfc78dcf530076320044c7f98c86413c2832301dbd2c1b35141f714e407dc19fc37f60818737c1dbf07fd03f5e95a12006ac8007be17adbd84a0007ff1c881abb074dd5981de107cc6976dce81079881ab3001df406bf028680a1a41aae064b1e841dbb102074d41dbd07fe85b41f3c001f2d07cb81f300798c1af807aca972dce8107abc1d7006acc1f3a075c81ab216b074a40061b2e5798ec17ee0798216a5ce8107ab8006898197407ce018002750a1a12882077b4286a07a8c1bff076d86d0007d941f2c4b807d920e55068106ff41a2b07ef418a307cf019f1076e4283f1640648c006c981d77075e01a220a1876df952c10a0f41af1067bc1fab07cf12d41f6119b98500196f 0x40000000f04000007c1000002f0400000fc1000005f0400001bc1000008f0400002bc100000bf040261d8c100987650402e6198100cb9610400001fc10cb98280432e60e010cb98480432e6160100cb98204032e61010dcb988043b2e620100b97610403261841fedcb690403b72d41edcb60907b72d8641edcb62907b72d8e41edcb64907b72d964100dcb63040372d941dcbea6b0772fadac1dcbed6b07b72dda4100b76030402e580c100b76130402e584c100b76230402e588c100b76330402e58cc100b76430402e190c100b96430402e594c100db9610610e58ac10cb84380418f60843108041d8c420123d7baedc6219045ec1cf00e80a2b08aa10a586c1078063d418f6063dc1ebf07b801bab07b841abf59fd018ed22c773079bcfe1dc01eb507eb81eed060ac182d1e4101dfe078bc1b3707da428a40c1a7c16f06baa0ea5ca815a50a2078a01e7e078ac1a2701dd41f6806af01e7d5a30a1001d69078c002ea11c16fba42b61b045101f2b5fe0097530052f85941826166078fc1ae408187807d801ab7065c81af207d908c41e76))))))

theorem ok : empty (outer blk 41 700 42 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 41 700 42 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v1400 : CC8.value h 1400 = h 5 7 8 := CC8.value_turn h 5 7 8
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v1724 : CC8.value h 1724 = h 6 11 12 := CC8.value_turn h 6 11 12
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v2203 : CC8.value h 2203 = h 8 9 11 := CC8.value_turn h 8 9 11
    have v2492 : CC8.value h 2492 = h 9 11 12 := CC8.value_turn h 9 11 12
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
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
        exists_eq_left, v1691]
      cases h 6 9 11 <;> decide
    · revert x7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564, v2492]
      cases h 9 11 12 <;> cases h 2 3 4 <;> decide
    · revert x8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2492]
      cases h 9 11 12 <;> decide
    · revert x9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400, v1724]
      cases h 6 11 12 <;> cases h 5 7 8 <;> decide
    · revert x10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1724]
      cases h 6 11 12 <;> decide
    · revert x11
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2203]
      cases h 8 9 11 <;> decide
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
