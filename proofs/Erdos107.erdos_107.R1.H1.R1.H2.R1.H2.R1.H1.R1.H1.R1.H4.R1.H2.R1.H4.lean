import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1

-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H4.R1.H2.R1.H4: part 4 of the decision list in reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H4.R1.H2.R1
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,false),(564,false)],[(2492,true)],[(1724,false),(1400,false)],[(1724,false)],[(2203,false)]]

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
  (cond (Nat.blt j 25) (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x42b02b5c4c19c28028c19420bf7860e17c1842ec1c16071001a01a419c1c7b25d0241401bf6bfb268106d0fda858041ac00ba643f6a62010da983805865a00fdba40662dd0e81067fdb74090419c36dd4e010dc7538058cb7540907b1d50241d9ecb7a076bfb1e81fecb6090402662d952811bb2d942410750003fb7141feda769041d3fb194241329d7192c10dc654804198d0003b2d9413028eea5d02410a40da985804365d0e01859743a0403b6e90107f0793c1e90078fedb60904369d4e0156e9d502410db654805b65432090400a974380436a5ce01b9742090419821d086010660eda85807fb714241ba8530904214c8601532760b042a5d4e014821d50a016542109071508424197b654a065f715281fcb6509043b65ce016c054321090590c84241b4321090710c84241321760b0421d50e010dcb43804021cc801b975409042a60ca0198b643a07b2d90241fcb640904032d90410fecb9807b7190241fec64090661f71ac1a87dc6b04a0da9758042a5cca01daecb9a043fb6a201fedc40907b7f2e68197dc43a043b65d60100aba9730904b0d9732807b7f2ea81d97ec6b043fb66201002a5d4a010da752806a5f71ac1da7ec6b043b6a6201 (cond (Nat.blt j 2) 0x40319004100dcb94041c49327540a065d7192c1ec9754905013a24012a321540b0594c842416818a62d94e8100289166e61d0241001bc4e42b82ec2b40135084e02e84b82b070ad0fa0f70f90f8004e03b6a0e010f3a8b653a043d03d43db194c82410f697dc65a065d6d92c10fb1291350002dd940100cb653042d03dc02d94dc100b753305012d0ef12a12e12f130975dc4b043d400075401052329750a040261d5c106f18021d5101987b54b04cb54320904a07654380400a87438042f802a1d8c1141d950a010a497c654a0439029039fb71942411c3ec0cb65409042ce61ed96c10eb008754604400754030400b10b20f80f90b60fb0bf0e10038421cc8601b97320906e9cc82410dc9738043729ce01062fedc609040372d9810fedb9807b6d942410720a50be0e10a3542760b0450a60af7c02e5d0410adeda876906a372de813c814628007707953b6a5da41a9dcb7a043fb69601064cb732090460a6095321804294c860195b743a06976dce81180008753005ba9b753a042a614e01edb7409042a4c8601b985409064edd0a81085421805085d82c100d38194036a608138fb985309042fcf07400dcb76041d1098b753a041991413494000371d941 0x5400edcb5042fbb72d8a41edcb65907b72dda41981b60b0449468ea5ed96c10cb7438043726060106c1ec00b754107b72d5241101b1d4ed8ac107398cb75a0401390cb75380425d4c601139754b60b054c6d82c145598cb53a041a000dcb938044a8afedc769043fffb718a41fedc65904032d88c10be06c0f2170706f0312e585a44c0189d53182c124d01c753c62b0419ea771d681003e47a00372a001084a81804a1802e6144241074985b64b0543590dc983804021cc401318620a04c6150281318740a04c5d94281edc6209042fe61318ac1a87c65b0663195281318420a0481a8103b03e401311ac126431650b06dd7192c10b8a97c65b06df195281097543805950c4241014c5d82c1cb75329040214c4010a85318042a60c601a8db75a044905ff6df992c1e6431090400a985180402a61501518620a042a54c601edb62090654ed8ac102e61c824100732030401d080c1008732404021d0901987b43b0661ed92c1cb4320904032d9141001d8c86010a83218072d8c8241987b63b06616d8ec107c00a8734044c01f001cc8141327640a04c9d9428112e00532050432a5ce0112500a9734044b372bae6c10af932b60b04032d80c1edcb6090403194041)) (cond (Nat.blt j 4) 0x482751a20d65cf641ec4a42b8021cc481001a0021d0c810a984380430f30fa07397b643a0402302320fd1b327d001cc79888c89036a612012a01c1888ec4903d88b88c01fc3ec6c64c6d82c198b543a0490da9318072d7992c10b5a9cb53a040437652a048ecb6529041ac6a45a14c5882c1087531804075b643a055007432305d0ed8ac1b74310906e61cca412c2150c601b754329040150c8c10dc754806e5d4ca41ba7532907b1d4ca410a9754804369d52011ac06b1e9187cc0a85b64b042b87fc3726160126fec98769056fecb629041a07842a1cc6011e11a3005a821d0c60100874340401d50d8117f431610b04383d90c42410064313041844d1ccb63109043725d601247f09849c325f992c12623ca501a8322e40e233a85b62b0511b61b5005ac8825ced8ac1a85b63b042a5cc601125731b60b040a97b64b045d07a86c47a47ac4062ecb620907f2d882411b8261263007dc0214c9012220852108046ecb6109050cad86c114890984371d4a01ecbf64b046c89006c0923b23e239752b61b07f2d84241003088e08d87d44cc6c47f41f402361ac1af1b107c1321fc029d6d92c1c75e64b046f76bb2de811a91aa00c5d88281431620b041947e81ec0 (cond (Nat.blt j 5) 0x1a5db64a049e000e10f6138c643109048e8bd25f719281a7dc64a049c0cf8bd8ce8cf002a6148185a743a044804a84fe616d8ac11282f612232200021d50010e2402e6e10c42410043103048c43a82909a41fcccc7f4032d954100b654504adea2d90e810765408048affb2d9641178005410107150c4241073b65c50b04bc81cc1d08cc1d41d9486010032102048cf2d484241973b52b0400bc0ac0670a80a20a90ae0ab13a0b000c6521050772d94ca4106d0680765318041a6e5d4424110c88bf82d82a1d460176e61d4a4100c87fb714a41345fedc209065cf70ac1975dc2b042f9700031880c1531c20b043ca5f714e810ba007edd2d94e810a87538041cf194c42410712291e00bb2f30ed974804bd0007126d783a4bc0a9099c9a019836a592010e62e4b98432904021d0d81342d0b00432150428c7dc1a41c2ea5cca410c7c43b86c01ac365d520106926a0b32f52f303f2d94a4148bc4bcc9a0365d4e010d9731806ea5d4a41317520a04006813c12e409cc02d941410b60036a5d20127ab974329041d81ec4a81f2ea5942412c02d94d4107653080401950c010053101050c5482c1cb65109072d948241432651b05ce594a811e0006e88e0a904900260 0x17c186572d0e810dca858043f72a2010ac00ba8550469468802e615412613a13ad1ad1b3a52b61b0654ad86c10dca5280437254a015f73fae6810da531807adfd92c1daeb75a04027607407600dcb74044e0000edca505b431760b0428cacc321d0e0112416b36cedc876904492e5d042410087414046a87d479440622e0fedc6190478c1ac1b4b989a4032d84c12a017336b2790fb17216e0a027d1703bb2b91a037a17a00eb8ba172e400dca520499c6b10c6d82c1974b60b043dc7b5527922037f983b62b0488b72f992c1a5cb43a06a32d0e8198cb43a048c802a0c88100dc98004dbc0294c9813ad0a521080765f992c1528741a06a365d6810a98528042a150e011ba004c82f43f83e002a5d101120edc6529042a50c60126a27e24de40372a0812d8543762b044902a1d52012ac1740f9975b62b06a32dd281438752a042a10c60103fb72da411a20dcb9480468c4009fcaa2976e5281943b62b045a87a8a8859848002bb00dc965040372994100dcb6504d8c372a62011770dcb75804372dd2010dcb73804372e1201073373371383a88c44e4c90dbc3b69d6010e3183e03a02950c6010e30e40f117e0e62fd0ed985804cf003b6e5010f31391271bd361))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x13e20da98080436a60a013e11bf3f83b598b642a0402e60d4143c00b9843041b85e402e614c10a52a300643210402ea11c100ba8570402150d81edb63290662d8c281006310107b6d842415c2a8ad87e08e4aa2e90c42412600c9743804ae8dbbb725da411253603be1a700f6545040399514122f3c3a8bcc2c518c2b86bc2d06c43f726201a9cb43a043c773faea81edca7690772b992c1dcae65b041e4329d4a010ca753804a883294c601a53b62b04fb8fe87e88801c367add6810710d953180657290e81001d01cce9c6a8880ef88888e088ceac372d4e01ecbf65b0401be1ae1a40b22c32dd520132c2eb3aae654329076df996c10888ca8c3841b468c69001a70b9a43b62b042ac3290c601a9cb74a072b6dd2810ba001a4ec121b516017b13f0a5edb65290403b6a5410a5322ed9876904d2b61fa0b1987b62b0402e61141daeb94a042a610a010da4318040210c84143a872a050ea5ca81a83b62b04ca25cad82c130c61c8281002882b180a594b653a045b89b45b40682f0bb04f87c4e98c8c4fdd00da98005d1e626b08aec4e4bfc8c08dc6c04fc03ad00a975404fdc32a5d60123b2a126748a93b72d8641edcb63905d788a88f436a0c6013bb23f1a1 (cond (Nat.blt j 8) 0x1b7c653a04000b6525046a03c4fe05ec3f402a5910100a98440402a5d181a9b654a040369d10100a9761047fcbbc01950dc1008431204d8058884fb4610da9818051e13e662d8868198b431a04c95026e3c5cbd950ca41dafcb4a050cb7f65b0404f2a9dcb4a0403b718c1edc632904a16b267095431804bf6a56d92c1339518320a042a54420195b431a0656d88681b43c62b07b18842410262dd5281325a9c754a06dd718ec10b0dc7e65b048cea771d281231743c62b04bd8000cb875045980372d8410b100a9763049d018c3e52f85a0f9c032a5cc113e2aa3670e52ab0e62ac0734ad3e700b86030402e188c1339a97b63b04ebcab04cc036e94810fd208fc8b04da972dd2811371680084323044d44c550e18ac10fd0a00a9854804be9d4ad82c116e318520a0400ee170431860b043d8a91d06d82c11f1984b62b047aca90a9441fe2a82ac2bd36a32d4e814720f5982b61b04ca4a4683402ed151c296d90e812f014af4c00b740307b72d024100bc03c0bbc3c83c492ec008531206a37256812ec2eb0b100b7535049f03b03c0ec48e402a0c9010dc9828050fa0a5cc6810a821080402ff2210eb2e54632b8328741a05d0ad82c13ab538742a0403fd3a4 0x14784fe5391f10872108047badcb186c11eba5db72a0402b632243b23923a23c46623e23fe54310907d50c42412af2b02b123f1c357646adc6e54b04ea8ec0ad4ef004fe32900b974304ea32dfd52c1cb7e54b048e51951ad4fc02b42ac23a46c23b23c009d41d90c6012f63eb2382a1ba74329072dd0ca41432760b04afcae4b881a8dc72d884241238006521305656b3889dc0b72e3b98532904223b790fd0ac9c8a8c8dc7849d88e15a0bb88f14d94e807c79095671e037d36b42a33346a2a73ae3fd2b72b83ab537620a0436dd52010a1a9b754a04d0a984180652dcc681418530a042a504201006dcaf86e532bbb9752090582af23246153052ca87db6b04dcc4c8ab45840b987549046dcacc1b87b4af4da81bd3a4e9c021d4481190f51987be976dd2813a9edb732904c9145d8828195b731a041b003395225231e82bb5293212ef0061b02ac3633a04b4525ecb876907b2dcca412eb0dcb85804bf616dcc681001d50c6012a80c980ab53fc02e5d4c1189f05424008cd0d952734690683700c7fc0261d4c142236927a2352664f55252391d49c8dd49800875218049e88dbb2dd4a41fcb7529048bd3c548548d48bfb188241fec652904bc49d662dcc681)) (cond (Nat.blt j 10) 0x10149d4c11b54d403bb623fda976904036a5cc1a97db6b04025d0d014354251f7067007631004c5d84281317640a072dcc42413a90685e643868f52b566a5b743a042a60c2015be008310104708b8949cf980328541a040261504142412952a0a95328054ca1c6c100ca80214400185a530a042a54c20100a985604000cb7430506064ef4f8116c859256d90e814325b03ff16f521edc7409053e54dcfc804334325364314fa42c42f56b16f23e4f800a5324048ed6948e403ea4e82add3182c12cfeaa371ce8142c5ab22e98dc73a0518858c19968459a0a5d0681014a03f6a0e015b33753722a4a8b743a06a2dd4e813e24e0fed976906dd3186c1420731c60b04031d4d413e542a42c95dc73a055ad657750ddc0007431604be0025cc4813fe57d52222036242136326e00cb74506dd318ac1edc6109072dfd92c13ee3f0cb43109054fed0b186c13f4393dc3f6a06015a2a85b42b06a2dcc6815a24af31336a7710e814a9b7dc43a043aa4c601568a9edb7a06a76dd681366edbf64b04fdd4a5d068195db43a043b654a010075784a5edcf64b050c7182c1a8dc43a0663710e813fe0ff0ed9828054f048448004a14aa3e70db731804f96dcf18ac13e2 (cond (Nat.blt j 11) 0x12bb33db943109055b0ef9094efee6104241008741605196e6188241657f16809fc36a10601519d0257e5e36225e15a2003882b32dd042410e5398f10853810892c8cb50692fd0b96819817dd7d836a50e01719c1292616d0ec116ffec6109057b402a15101478535a9c654a05088ebd2c92b96f836dd4a014b3198858b50b43a9d4b186c10da95280767b1d6811a10d9543804022f4742a2daec75a0404b05b247d63aecb74090404b12d8e0da82018d4ddd4980edafb9b058fbfb6dda415ac0db7438058a02c0fb806630ea2bd521541760b05e5ea5f32680ee2a100c9743052882a92b82b81d402d90d813e94a83ea3eb2f5cb7e64b0771f992c10aa479626dafcb9a07b1fd92c1098a0bc98b18c18b8016a46f0a600fec65050fa5d318ac127bfe63109048b929d78c357c6283ea3e75370b462a5e70b595dc43a042c57c89a0fc8018fa402e5ccc13e652f432c61b057bc2e02e420b0626627628014d14f76df98ec14780b82a62a143f2a32a502e5cc4241512d97f871b25ee932b61b05ccb186c15f10680720691aba8dc75a046b4a846850e82b4a817ff67b1ce8127d536a5d932a049e802f253f537154a42997f12cd087182c136f93dc42a043b64c601 0x4361d0e0108743080594c14c8420106f56f374983b52b05af54c3f2d8864106200cb523057a1c89bc9be41890ac1c2ea58864107083d962a04c543962b050d4842810da954807fb148641ba952190765bb16c183d952a060e594a81d9ec65a058c654329059c405e96bc3bd5f2010d8ec643219042f54d9ba9a92e5cc864108732080425e56b83b95ee019f90c9442c166a42f012b19d5bbfb190ca4153011af4d4f933c5d0bffb1946415305315326543219040ecb7429042ce0e5d0a81e643219051017c802dd51416360075432050c9d86c1437463354b4cc93bfb2d886416b26b9fec621904fe5b88fc92ecfd32d948641075210804000b87510551ff33f08543080436150e01437620a050dd8428100d87540490832108050dc84281325ba97219051d11d6d8b186c16a46b40686b6d87ec6b05ad03fb60e0183d972a0405f116d5f0954b62b06952d8ac10691c96b562d1ee6b0140b75c62b047806abd94842410002e9d4411eb32b3f80da543806d5318ac100da7540767b2d68100dcb540769ff9ac1fecb7690437150e01fe62109076bfb1681c54e62b0401e547500cb97604032e1c414a33250dcb958054bc372e92010dcba58040372e9012bd32912f)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x58901d000c840410724ae4af08431080421cc42010b2102b97972dd50a410787783307273315b6c64210905b800421005432504188cb0cb5bb5b8529ccb8aa8185db894b70074325053c50dd886814b46bd0062105048e10a0a844b5bd95d6a52d8ac12ac4a80d9421804ab7b1fd96c177877a779d9ec74a049e0af800716e71e715bc550d882c12a7543621b05cbcaa08c5c9ddd25d2d8ac11e57756fa274774018ed0e8f00b6426048bb2d084241723b74c52b07f2dd0a4176e77021dbdbd54b1b6ff43f973c21b05ce58868143bfec210906ea594a41d96ec2b04365952010003b19541268fec520904e0262d882814fc6f45216ea15d91da9d94369d0e01762a74b62b047d9bd3d508424100981afc6c4b6f20163316b96ba10a19bc5abc1d8066d734548c8cc002e5cc416b75ea6b8ecb6519052c02a4c8201437651a041d94820193b642a05b9fb2d48241421650b065d2d4ac16e7011f12811edca929c8c92a0ee58c00076210804347a47e7282250703e7843b62b04043943a11bec832b67273172f3498ff2dd524137d681e09811c1aa7f2d946410002a60c8167a5617224b5ecb7549042a72df996c106867454bf05bda918d88bd7fd1f406f40631e3 (cond (Nat.blt j 14) 0x4b0fd8758049016a02a82fc1b8384036a59016036990e010ed8738043f61ce01a64ec2b0763aa5a81d8fea6a07abf2e6810002a5d941069859643a041bc1c14c41d97e81d508601cb654290400ae00421050402d0c94167912b06606054ae1eb160690707fcd97ec4b041b3fb108241b7c652a058f162b609752180400ed39b9dbcc06eb0ef5a472207412542109fb03b0a6ed7af35bc803a23233a377a87da96a04a076cb543190477e209fd1fc8294a9de942cc00d74802d909417a12ad4c00a00b053b1bd52c177f7efa97b54b05dd001242a277fe5421090406be0dee8387b2d952417b06e601300b762004a932dc8424129b8e62d946817ac0065211042dcb89f92dd710ac17e519dd04074ec4210905000ec6450567e2006773fec64290497e0766001c8307307406f0761051806a638f7bd7bf7be76448676e071973b42b041c41c81b41d01d9086010d9643806ea590a4102ea5d0a4115da81a0000b6325041cd5b802d909c163b765a97b42b04214c4201cb7531904967afcb654905ab0adbfb1952417af007652005ec1ebc365d4a010d9721806ea5d5241217540a0406a65a398b652a05dbd2e41edea1ea9ea4aa5de83f5485902c12a50002e590c1 0x10e31b7a96b54b0439c7d03e81864973c52b057d46dc6e40006543305e10012f0542108046380061d1699ea87bc1a07b891b61f702e61d0a4107477d0742108042e72d90864177db98654905062538d062a56e48007542605de07a5e907a018836194a01062327541a047bc6886bad4b106c1481881ec2c836994a0107607da65ec4b041f81fc280036d0f70d875380418310ae1ee1af973c42b05ce590a8117e1ed1e8fec4219045f9d00d1bc0616a81e64eb01b94ffc5df2dcc864101f0732108072d0c86416f522a0f61a70d873280439401cc8581b73c41b04288392ea5952411836a5ca01ba97319041870061c81e3fb190641381d90420100733acb754190421d4ca01325410a04824a532641b04a0d9653804073976587d965a072d9506410754108072d904241fec410905ca590681d96ec4b040fcb631907f2d9064113c6e44ad0bd1a8fcb731904c9d9068198b732a0400b70763208041940261d04172a06772c063060a0182f3e63e77be77b08183a060e04ac2a5ca5cd406c1f72d908241b9864290419bf2d90a410760d8643804bc01833060d127e42458dac61e590e81b43c21b041e439c36a596011deb9654290470fed878041d5082012092f9)) (cond (Nat.blt j 16) 0x5af92dc5bc226a56f23972c1fe2632600648018a7064841922008f4af64321904186f06294214c8201371338327610a0418fc2e9063f818fd2b0566753c61b0654ed86c12b40d95328040063a0fb08dd6b8fb87a5ac59850e95e87081867062a418e45676b626222f236061a400609c18b05250c8d54c9d86c106298ca4ea8cc8b808c001f123f853b62b0558d3e8182f72a72967e570060fc02a1d5013390608004bb2d90a410b61ed23b537642a054fc18a9060fc182000032dd54100cb753045a002dd900100cb64305db32d90ca413a5076430804e8802190c016310af1b819fe018bf3e72671c822722a76e07aecb52190459bb2d04241973b41b0418bb0aa22f1e24eb6fb66f060c0cadfc9eededc3c3b2d502415ae011c81832061a418260a40638c18e51418b3ecb631907b2d9064122076753016022becb7319042942980506e59b83b44f8b00743210429019c7b9506bb73c51b0419c9c04b04b44381ac23a907107207307a07b0740fd075062f81f418bc0c00628dee41d9e941dc4b81e018bd07907a062ec1f1ce59068101ec9ebb2d508641f543219047a87a460ebfec5109043f818b81be062d9ce59468101b6818b6060f1798715ea402d95101 (cond (Nat.blt j 17) 0x7d90842413a8a95b62b04f80ce436548601065ac196d065b0c951b1de80064e803b2d8c143d0a85ff7ef1e80aa00ba731043062d93dc18b76b5063b818ab064f418ae4aa7ef4b35ea1b706c537621a041841e029df99df0ae018fa79b3310018766eb063fd5d002a5cd815e70a95438042a4c420122a054310804d7e300eb64504192e0a1071217640a05a0764208046964edc86811adecb4209072df90ac16f6987b42b07f90842410a872180403fad141061976bfae6810628c07b5220148b1db1b8018a137c0618c182c0a874280402a1d1011b9061d42a1086013f04ad22467c0033ef1b700642130418a2063909a402a257f0a8320805edc183c086cc1870061bdaddd90187b6b8061e9ae40062f8187f1bc2f80638799084241007f0906f0b50818fc06b7b21ab06d1f10f2064892ec183c00aa819224ba061e818b1061b819200f198b742a04187037b0b47a82bda97b43b046a08e45e01928b73c61b043b14dd906810649c1929064a02e0aeedf190e81432610b04034a8c18fb061c92cc1873671062a81867063e4186a62e4b746f15968394efc2a41924064981925062ac5baea5d064107a07b507fc3a02a8382616dcec1327410a0450018ec735 0x15819e1062cc5fc5b45dc5e54c9902c1173008e4183c361003c43c8183d0f34770f44750a7643804010c404142f177060e0db4a066bc196b00da974052ce5d6d0ec13b1703ac5062e9b6aa2696a91fe6a71a309bf046f9062b1bdc04a323772e315420a0406f91b71b800186d065e41d94ca01168b65c43b0418af002a4a1f72621ff249bc5062cc5dc19b03d1066c419b3066c819a348c85902c100cb6330662d8ca810019734019640be0c2066d019ae4419af3b8066b4197b012b4197e4373b74af0019322206bc1bf2217a5b54310904884187e0629801e37b54661e41400064215045c85d07a419a7066a419a81e86b90fd317420a0400671eb2361f31fa1c18a716b006321307d0c84241b7c632a072dfd0ec1ec6f43b0419a00668419a2029ced0ac10c19a5065fc369cc601065fddbc197d73d011f46f1db86911fedcf10ac1001d8c4201b986319042a802dd95c100b87530402e5d4412ed00b9653041a47c44f0b2f3065ac18e25230638db8418fa062dc196916598b752a0418b967d4b54be521760b057d037f30a9090bcc1e13251731781ba2231b8006f4689fe02881d407ef5207a572e5271bf074287d90b4b85f9c19230670d974280436a54e01))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x419ffedc642907fb7192412d2f90dc3b49c8193506890c0f34bc772008731404021c84016abdb6e43b076db90ac1dc6e42b0418fb061d0b676279edb6549041e41864063881dd4c5902c10649ddf12c018af4f60b5061dc18785605610019a2067d019fc4f84ba067c44d13e8372e0a014b342e063ddda5ebc8ec1870067ddd9f71bf92c12f9fe431090419674371b90ec113152382b731a053d82a6042017fa0a9821804186f0082102066318ca81985c63b041ac19b100281d12e12f061e84c0032191c11304b1c84310905e46c7601b4061d480679f2dfad2c14ac0678c4992990842e018ea73c7a20ba22e0618c192373a2ed0a2064f049c306499ec419fa3ea23b385063e0c9bf90c8241142f9ee02fd1b419610148d68c197a4f70a23a7985b42b072df90ec12819a9e43210905ed0036f0679d5f93fd5fc193f065d8193300da98406e60c42414ce8588000c840016bd0042100041864ba83209046c11dc0214c9811751b07ad1f8527641a041dc70e1067a04067a419eb067a88a45fec432906dd710ec100ae51edca91dc8dc18ba0019b71f8476062e48dc18294e909753280470019b81723002e5c8411a1972c41b07f2dc864112eba96409045f419bf (cond (Nat.blt j 20) 0x42a594a01025f6d0e817a70c006684196023923b0050f10f2edc432907f10c42412bb6ff12c1280cb53209054cb106c1fc53219065f6d4e81edc410907b6ff16c1b65dc4b061fb6da81006ff150c86413a7edcf54b045edc5109065cb146c1432c51b044069b0096dc54a041a2d22e0ed97280407c19fd2c1a265671a00a824196f181a65064bc1a670623630818282b273f2fe73e2b373c2380b77b10b97ae06585eb004654770075312041a2bb64c40b06d93142c1064b81a62065a5dbc1935736064943064f41965003473068e41a3c064f9db4193a534065942fcc5d50281064ec196301fc81821068e8aada2f72ac008a82c8021cc881068bc00ac0699d9c41ec2a5486012c89c3801c81a270a87328041a3795b732a043803065a41a38068d14a81a31602c656d8ca81001a38edcf43b041a39068e01a3600c640304c87102c10fc97dc32a042a5c860100193a209a488c896d9310ac12c47e37f2068ac1a2f068c7fb710a41068c81a31733431c20b05cc40060990b42bed8b082c11a9064a41a27068ac1a2d72f067ce5d370ac1009dc588b8819e8065989d8f91fb10f019ff0688c1a2206891ba81a32068ae9765ce8106588000a9876041a34435565 0x1068fc1a33069b01ae43e06a34f3edb741905acc1a37427610a040427081975422067b01aea5e034018ac96fc7d419eb200b9875390418a31fe4801d8c8012b7279cb63219045edb641904ab56ea976d8e81067945b987419047b80065b019e306b856dc4095320804294c8201527068853b909401ef6a553d987b61b06612d86c10c1ab3672328410a054c52b819fd4f7001a3706aca60ed86c13ff0a83108041933a8db73a0403f207f0a206ab41ab6068cfb71886415326200c7dc1aad3fb1bd064c14d036dcca011b903b7190641302f49c06e01943a8cb4d211c5cd5ce43d8021d4881004807c47c8193d1f35770e51f45750e6123531060949e4193a0b943b0700f07ac0f1064d0a855a01e41f03a1cca0106a98706b853881aac242c02e95b5399a0620679019ed0bb56b2819af0b6603d457320f3472a9b752a04a0a92108064adcc6810296dcca81564180069941aab4a9183f81ab90ed061e1cb03b2a16d0ec1069a01aa800dc645042a02c9a066f019e50b3b72c41b076df90ec153f0001d4c981067d4fc47883a8c065e0fc0306a9c1aa3561edc6549054f819a2001aa787ed96a057066825f150e81fedc549045743a89a51a96dc4b06597712c1)) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x57e0182d472267060896e01b2406cf807ad53e53da9dc73a050a40301909991c91b41a27089b0b9c425498d5bf06bd41a235740ae060a8ec11bc9909a16d5eadbf01b3b7aa56806cf5ffc1af1001a7906be41ab4069ec1b66065d44d41a670668c196d06a98ca15028106ca80269181af20eda8280419ff0aaa8b532a0568c18253ab46a241a637a516d4f186c1262a9dcb5a055b4006cb41a607a2b61c60b05ccb182c15a35790659c1d15a81cc1a6d06c89685b8400f306c841aa706c8818784642394675aa5ba46206cc019fc065e41b32143b6dd601b7dc64a041a3b77d432c60b048b16e8be56ec04f65b10730ae22b06ca1dec1b38001a3a06ca403fb6901069883faa6201180261cdc197b743a050f002610d8157d2b6066a8ead0f03b07973c61b05806bfd7d55f8a227061d4000987330425cc420100874300401cc8441061bd3068fc1a61210d838c3981afc0043205041af05efa97ec6b041a6a0c1af00619bb190c241434065990bc04f6db952c107ee543219043ec19f400b90a98c9d9468100b753005bb0808e5e7067cc1822067bd7a419fa32c279067c4ae00065ec1931067c81af05e67fb6d94641069d90c509d509d86c1064f421508201 0x140eb04d480fe873804d001ae0367065b41a3c3ad06ac0f93f2d0c6413ad46e5a906edffb7086414223a8964dc2b042a190e010e86438043b65960112da8ed96a0402e59441061f4f941aaa3a83b86a20fe8758043aa1d601e8fda6a061e990e81a64dc2b04000432130418bbb943219053b000c840c10063211041f019b50dc7438040321d1c100cb74707210c8641332063c41a264270a30652be2bf17d06dec1bae06ce1d645945a03b81b7e06dcc1b7c57c2e4973b51b065cf106c1973c51b041b3936979f0f206dfcfd03e85b975319041ba0973dc1b041b7e590cb042c100025d4d0106bd0032dd5c10c4a6db71528112a069c83dc49c60fb34cec0fedb51907fb6d06410f712e141a6f0f40d99ca33033833a3320f30a9653804006d80787a965a04cd03c0cd4af803a64a896db54a04b842a590e01a96db5b0400699c1b3a32e069c0063eb97541904c98c9c033547f067e8cb4cced93042c126f06da7fb70424106cba5d3706c100cd11f0ab96321904cc11e81b80319044100c651104cb3fb710641fedc519041b6106c9c3b658e017ff0ed9838041b234f80f1269068e49c02f81afe2b9068c400678c1a3a111d11cc27ad06da81b3806bd01a26) (cond (Nat.blt j 24) 0x4ff4edc3bc3e1d0e010e87438051b958a1ff6da811b300b654607f6d486410e757d0e8749652a06a5b716c100ec72dd086412fa44ec921b057a0eb4ed4b706c1942dc1b06d0b706c1460ea50a8107d1a9a9db54a0594e50ac1b965219041cd1820e994a8106c929976d2c13a807d0e865380400097637043aa5ce0106fac3981af06c84fb575060c6a0ed0ac1b62c41b041803881b87e0e80e84bae0e590a81b42c10b045fc2ea0ea58a81962dc1b0403ca4a743306bd8546a06eded9314ac11f2063fbb708424106f8150f086c1013841bbccb6f54b041aff00c650305087142c1217650a0441e4001aef06f885d01af80a43fe06bdc692a7b6da813fc4714ab1e297dc42a065f6d0a81fc42109045e001a31e106fbc031908c1653c42b046e50e81ab02b54b5b65c42b046ee5f150a81063845a461c06bd00c7541041abc1671bb06fa4032d08c142d1b4983b42b05bb14e1487102c12ae97dc52a046d0027b0d5f88d10e81ba22a52fc6a84e9b62c21b04d881be43cd841be61b900fbcd3b9b43c41b06d0f042c15b306f84c0a007a101be30651b685a973a050d41b7d537421a04bd8cf406be759643a04180da44ed0c91d216a58e8185a643a0509e58f70ac1 0x10e2063f83841abb5eeedb6219047b81c7e77806fd83ea1ce0106e8d08c1b7f4244254313be0708419b212f066981baa4bc5ef06e857b90989a3d652a06a3fb5a81d65ec4b0400709c1ab227e628071f01caf070e43b01a265283c3aa1ce0106df802a1cc8106cbc03aa61013fc06de01b2a1e30d688ff4ff8edc1bfa066ac4a0197f77206e8d2d57a01b7a5e73ff4f70a86528041c7f0ef1610b83f90b71fe270002160071f81c7247136536636c58da800b6063ca60ec86c100cb425054c9cfbf2c84241b21c20b053960e588681071e11f0197a543fa9ce01129a7ed96a043880071bc1c2f00eda82041b3c064e95c02c01d4c420106fb41c3206efc1d4c86010fa259901c7206c2d4b002590c0100b9431042eeea58c6410b6b43dc2b042f47a6e594c641542d41b65352891c41b6700ea96404fac3a994e010640630bf0158dc950f4cc92dbf2d082410a25b953006d9c1c294e006db000ed9438041859852c8193f3ef06898ef1487f2dcca412370659c2c58e077294fd5214b2739421a06a5b70ac1a94dc2b043d43aa50e010ae4661bd00fea84042a405365b011ccae5d50a410e8753804edc6e4ef0c99d786f03ddf06000b4a9004210204ee6d9370ac1))))) (cond (Nat.blt j 38) (cond (Nat.blt j 31) (cond (Nat.blt j 28) (cond (Nat.blt j 26) 0x13e034f9a62dc86813a436a76dce8101588bc01cf006fc81a2106fb9fa01bf952b4fe06fc13fc0073980261cd4100a983404ad8edc6094fcbb41c61073b41c6d06fbc19fe17b06fadf941bf65284fb06fb53f005a94fe3be0c1bee067f4f801bea7e406fd402d50cc156e06fac1bf3001cea7e00739cbd5ea0edcef54b0ee4bc05543e42b041bed071a1326866a7e14fe7f356f004073a08dc1ce52e82622f33ee3b553adc4210904ee853b6379db7e42b041c29001be7467091a5689088edc1c263b910ec81ce407388053612c2e40a53108041ce2a5d983a0405bd6375e94760a321080424c84201069a1d0098637041b2008fed188af91841cbe46006f800070881c242261f6dac1072ec7e47a1b23647a0639819aa26f77406aac8dcc81047b6dd5241150e3f950c641b6c654a0771bf96c1001bb7072a8af81be0028f660a8100d9834043f660e0100d96300403f6e5010fed63804a072c1e987f07fc8a9dba61f18ac1985c62b051b0985d981a7d2292f2a3db72a064edd4a81db7fe6b0418abdb7fe5b07f9948641fe54309054b41ba82af001ba9066e01ba5066b1dfc1bb0987cb5b057d13857cc1ba61601d3abf6d9524146d201ca1a3db62a051b82a00 (cond (Nat.blt j 27) 0x6936dce81b73c21b0405f1060a4ab019bb7f76e106fc112aae65210904193f001b7306dd019f2071c5afdaf818b1094310804e0758c18af6bf521c60b043f0cedcf65b0653714a81001d6b074e41cfe074f43b6a120100a984206ea10ca415e05e77ff061a01cbd061d31950c641061d41c26074ec1a680002a61c41070d50b01be706acc02a6118142c06f882a508601241a62068d81c3a070999f81ab2069b419bc437521a041d2c074bd6e8290c4201060f41a6500d9842043b661201074cc3fb692010fed848069361ce816a40098dd6a1ce81066dc02a5d581066d4fc0fc96e1fc16e419310678018ad06689a94fec1a7c0a542180588c19e8fcb8769046064b81d240e506db610f18ac1a5dc84a041c6106ce01c3694dc72a05c87182c1007a297661281074941c3d010fd1801bab4617657e54627e33700a2070cc1d220feda38041c3b74f248dc756f4f553a4392fdedb6429045bdf941cf8073f0f883ea1d601641f697590e81238d64ec2b06d8f086c15ba016d14a44d81ba10083214041ba607090406ea8c941cf6073cc9c0c84f8d03e914ea11260001c67434196c8a527134009831304ef81b7e06e90020c4081070841ba7322073cc1cf026d2fe 0x4da8db54a06976d0e810f6538421a041cfe06fe01d23068fdcf5400bf802610c412fe0e300a843404f8ea371d281a8dcb4a0662d08681dc7fe6b0418fb73da8db43a076d398ac1001a3b06ce58f00150c4c1543861b04192b069e427cab01c21063e406ac0be071e01cf30dcac1b41ec1a3c072fc1b01aff066a81930a8db74a0528c0063d83f41afd463438521a0406c1afa06bed6072ed03c3c01a2e071e001d509c1631a8dcb5a041d6943f06ffaa5ff9ac193b521a07b6dd0a4193b741a046547621a064ed886810854108041bff417620a0402e7728721db5e62b0436d50e01001a261c18e6001cfe06f88197e072b4037195410bf66b069c469fb7148241fe521090518d8cb6df94ac1764018ac19712be065c9fc1d8c006e981ba706ea01cf1754c62b041bb906eedaa11a818ae543c62b06a3715281500075941cbf4ac5f96a5241d0c420106b819cc1ce906b85ac1fa98a98ac1d681c1d7e075b01d28075c19958981d72069a418350ed9648041a66624073cb2d94c6410c1d36365068d01a72643c20b04062862917312b965dc2b047e80062a4ac98b17fc1bb7001aaa06b94d067c01c3a071b88071e81d696865ef5c19f7a43dc2b07b6dd4a4116e)) (cond (Nat.blt j 29) 0x4861d028106b8d0ba63710a81012a9b643a044ac0190c941071d53e804e30758a4ed906816ee0758cd9d3e01c67071cc1827071c81d3906a8019b0070e41d3f013cc02188481066c909802266ed00872120419b0424019941db23f311a881a002150cc1007543104295bcc4948070cc1cbf4bb06c01ca01b01c3f4ab20533c070e003718941070941c47e81d2d0af081bc50d2e40075b41d314b412c001d2f06e181c92cc1c41d32070b81d34001c24061a9fa01972075a41d2e060fea6dd0e810769c3ea60e010c1cb84b4068501a41b41d31777070ac1c41d36069c81c9dc019c0073f81aaf06ff81bff070841867065bc1d66074acac4254c4201481d2f070a66371d681074cc1e00062b59d81b66677074cc1a71062bc018840c13310b2072e819ef069fae61842410618c1937073b41a3a61bf0180031d514147e0c1cf806aa41bf8073d868c193506ffc2cd2b0389d8438c1d2f101c2406ce01aa898dc74a040101bf67b1064cc1bfd0b14aa73f074b41b7507684f4bb0659c1b36438721a05af589c1aa294db72a042ec5fc1de5001de2073f090f24a893b421a05c10196306cc802150c81843c61b041b6f0b9060802d9291ce404b42092c1925767061 (cond (Nat.blt j 30) 0x45074941ae3921b60b0460da921806a72d0a81001ab00778c1c3e070f01de70c1c36140077b01af7071dc1df806c841b23421b60b05ced90a816720dcb428053fd4fc1c32b75f64b04307987b6bedec1076e01e3e077d01e35070980079c01dfc075e4ed41e21077fc1c67001c3c06c841df006bea6372de81079b81aff075dc1ced077fc1dfd071940070f5fa9fac3f72e6010dcb928041c6b06bb5fa81cf80dcba3805fadfb01aa806bd11a81e6a3a74ea6bf2b6edc6319058a52cc4e01ce700b864305af01cbf6bf075881bc1d3606ea01ba9062b984219041da000421030402190981008742605c074d81d25074e41db7077ddafc1df66818f906c37c062bc18e706a9802dd0c010788dbb0e075901af5071901d624302b1060edd07182c1071f40310c9412070a98208050f002a60881008320204d00a832504187600a9836042a53c800678d39c18b7062e4b072dcbbc1aa2001de62f6073d0dfea2d90a81a8b752a04187867f4e44bf537536062d050718257710a813ee0074ec075acb6f8075b4dc53894881c71062881c7d177062b12f4fb44077881e2637b062b41e2867d95db42a054d03b654e01007071e41d320789418af06a9c182b061b01c60 0x147efecb6490559725f90ac106dd01dff078800074074c93dc1dc321d0a0157e074bc1c6153a3260b006be01da90b2076d01c8196f7380e200dcb80041dab523071a81924075e81afb076b81e2c079b01e6b075dc1c7f06b240372a1c1076f81ce2076f41b39075881de2064068801afc6b61c1de5068f01deb073942a150a01a8cb75a06a325d681072c41a6b218540a052c01a3c5a006bf2632d0a8106bf41ce13e83e7001a2806bec2941afa57e001ab5701ea107aacc06cf032dd4a01074e94ddc6ae0c1db8071981a37078b8325d0a01501a3706af81ca7074b81a65594ed5ec1a686f65c1af75ae60606ce44069a94f41ae5069c80074cc1e3606ad01d3506bd11941f52a836e08601068d54e55e41af536572d0a8106ae01ab906d901aba3f106aedbcd6ae94ed86c10dc95380437294e0106af6972d0a8106af83694860106af8000b8757049079d01dad074a81e3607a841e2d074b01c7c75b642a0402dd48c1078c94bd5bc02e149c12b506ab81de6081d2f075fc1c30074e41de5381c61400074ac1ae936086d82c1a8cb42a0436a08601001de3068901dfb079a802e60941068901cfb070c94a15a1b8c1dfb753b61b041dea068ec1dfe068dc1b25))) (cond (Nat.blt j 34) (cond (Nat.blt j 32) 0x1001e34076c41ba2072a41db31e806ea25d6d86c11e806ea421d44201521b60b046dc1877071a836a10e01951b60b076a7996c1dcbe65b041afc06e890ea5468194cb52a0650ed86c106cbc37290e010dc943806932d4a8106ccc36908601eb7f65b076badd281001da806e981ba706ea01b34081c6e778066c00070e8da01c3b201e2307ba41aee07a89e83b65d0a4100cb6250419ad071efb2c84241973b21b041df30fd973807b25d0a41230078dc7078e08a81ca6076c9cec1ea55a6001e39079c41e3b075c81d2073a078ac97f719eadced88681543b62b05ea0372d5201072e01866061a71d398ac1078fc1ab706ec819f90798800668f6db94ac1772079801ae0db6fe5b041bb3165001da9072c5d52d8ac107adc197ffedb629041c7f57b07b8c1e68079b01e35078e3b1d50a41071ac1e38001e207630cb74280402e1d1c1b842109041abd297c81d3dedcb649041eac4b0065b5db01e01d7006bf01d95f01de46f16e15a14ba07af568c2f1cf81db3074e56881de94bf1f94b600e4325052cc1eb2065733066992c9cd2a2d8ca81066dd4a81b3da75b62b041dba071b41d620c1e26078f95a01be90798c1e2c078bf1d790ac10c1e2f001de707ab41e6f (cond (Nat.blt j 33) 0x1a5d743a041bbfd74e62b050ed88681063b4006fc01abc63923a06b941cb406fc4681d00b752505532dca8106ced506fad89818e9062ef73ae5681001ef0295e41e74079dc32a1ce01078f18cc02a1d081069b8032a6101072e1fa58c88a01df306cfc1a2117406af81e6106d881cbf06bfc1cad06f9d9c81b6862c06fe0183506f98197d06c077d9885694cb72a05606e06d8f6bae1281069feb8769041a83fae560106df018b20fdca58048b81ab0001b6a0da86380402a1d84106a06f941dee06db01d32074cc1f3e973b61b041b397e97fb078e09074d81eeb009743204329d0e017f874b652a041e6806bf01ea60699c1ebe063a81bea062d81a68076fc1d6d7bf062e5e9c1e78539421a04039949415e96aa72dd681a9cb54a041cc1b01860001ca7072b8b06c941a2d00ba753041bb41c1e62076fc1b60077857bc606d981bb74c036a110116672e5c84241721b60b041b34a4cb72a056001bed072d41b64079b4187f001c7907ac81b2b06afc1d614c1ae2079b018be061fc1b240ca5438041bbd00ca754041aee0002e5d5c1061901834141c7507ae41b2707a8e632dd28107484e068e4325d5201062e01ae406bf9eb41ae706ee1eb81ae9d9eb74a051 0x1438210a041c6d07ac41a2ab87c65b06e0b186c1070ee936e0a81edb8769041ebc076f02070d48e19c01de30018be074cc18b5065a803c1cbd069a81e346e806ba41e305f5623074fd9c0182f2692770b43108041e36073a41a6a074901c32072e89bc1c38060bc1c2f071d0029d500100975400432a61201073e81eb6079d81b210cba5480432e55201edb4329041ea7078c41c30070b5fe43076d81da00699c51b0076c81c34078fc5a41932664064bd8c4ea692dd4e8127223d23b23c001b7e070b0036e9001074b09c01eb7001d7c078ec1eb40dc9848041f7d0fda848041d2e07dec1eef074bc013f06bb0394010c84417e8078955dae618ca4106ae5add7cc1e205e50789c1f3406081b06f901fa9070cc3076b41d77076ac1c2b064a00372e10107de09841eae001b7d060b42070cc1eb0073e81f2f001c27075cc1e3006eb81d7507ac01f76079ec1bea06ffd40e200b74230402dd09411f0743b61b0610ed86c1edcb429041ac1f29073881af307bd199c40629550ed86c106daea32d528107b001bf8103e82d41eb6076ac1de807ac4785b621a047a9fed7a0479818f52a620700036dd4810e50fed758041bed076981eac0fa9858054e1c86811e12a1)) (cond (Nat.blt j 36) (cond (Nat.blt j 35) 0x1075dc1d802108441063f819750738c1aa00790019a1072c81d75008430204c065ccdcc1a7e06ae00064941d72075cc1b6c2c036dcc81067b8dc43fb5ce01069e81ab5b72c51b07b2dc86410874208068f5d0a81069dc1ff4d7ec54a05509842c176c07df41d944201527001bf4e654219041f7a078f9494cf109d9468136b07cf76df952c1001e250789c1c65075f41ee5987c65b0419b307284d901d6407dd81b2d06cbcad41ff598dc54a052d8006b941c7b52007afc1e3c93b542a04d8490c1e21071851b9d0b186c106e8c1f32078b0cf85a41dba067cc19af001eff2ee06428507cc41e2b33d4fe168076e41e642670ff990824126723a07eb819f1078900401e633e8edd0a81313f41a6600021d4c813890699000076430041b36007543704880d07bdcb99c168f6e0a81001a240085302041a24076940537610a041a3c181f24077f8cc04ec1dac067948e88bad4b186c1fe64329068f6d4a81db5e64b0406f1538210a041ab93c0077ac1c2ba5dc74a041df1066f41c2b00a5424059f41c3c070de5771d281077d06d01c3a07ee614ad86c12ae06ad0073008421080429084201094210804192c06cd018610748c2a50c2010748418aa437650a041920 0x10dca838041ab40a09c03f7290107ccc1cf1065e41cf31a5076d85b83dc1fe8dcbf65b041b7e0019a95c1ffb06fbc28280a09019a107cc4ea400c287207ee01fb907fc02836072e41ef1066d1db419a4081fbe07fd41e39078e81fe2140079a03001f7907fe028210799c1de106591dac19a2077f82078881ffc07ed0283f07ecc30018b676b1f5763070880fecb619041e2c078a8282d001dee07bf01ded0a1a01d26752b41b041e2601a99cad906810638020030a1a0283807c881f71fedb659041c6507fbc1ffc066a4197500806fe4019040c1543610b0421d0420107ed8036d95415606bb6d44241974b51b041fe807da01fa70a0901ca7075e819a2003f4207e9828230729819a10c1d790659c1968001f670a0b41fe60a0b1ccad86c1065fc1ca4070ec1e6b069ec1dbf07e801d20070941ff2f654219040078ac19b8066e47c07c41e3b072f419ba07ba07c819bb066f019bd073801c29073958ec283b5780eda43805ae87c928da901eb5065f0192e7bb367368003210404ca01ca0070dc1bfb07aa01abca3b642a041eaf068f88ec1e6607bc83b694e016230730645c193b062c8ad4015084c14c1f3732607c062141da2072b540c1b7006bc41af2) (cond (Nat.blt j 37) 0x10a1d8007dec1ea3079a8407f98286524286e97db64a041e6a7bf0a2c020a2ac28ac0a1a028ae079b81e7e7b87b0001b81e7707ff9ebc1fff7b7079b400a2e828200a0e028a707ce420a098283d07a841ea20a0a81b40079b9ef1eb5ed40edb63190423ed07dd41e7d079901980064c47981b479c01730790a28c0068c5ad028b44fd01af41fb807ee6a3725e814fb001d3207cec1cb9072e81ea000dcb63041ea0edcb8690402e584c15be972b61b041e6a16b5be07e88282007a808066ec1fb207adc7d8f8c1fb7073c440a1c057b0532961b041ea606ad1d52d86c100286e5be066f16fc1cf2073d00832b61b041c2aa5cb83a041bf85b55b9005882876163101fed077ac2824070bc286a073b41ff9070c41f25067a01c34063b41e63066d01a78066e07f0ef036a4ca01070f41ced079ac1c3f074bc1c610718c1c650ca532805e9c007eac28710ca9728041f29301c6c079f05981cfc2019b8432961b04195e90282906ab25d2d86c10708828630da8328042863a8cb73a0419b0072ab6a7992c1074d616a50e81072ac18e377b0019bd065bc1c7953a972a0451f21e50da853804036a150106ff019e9063f81be10a0801deb005066e4196b071d41e6e 0x10629ca7f1065bc90970a1c028fb0a3e418bc065a99d80a75b43b046060dc98dcbc1ebd0a3f36bf2de810a1bb2dbf92c1c75e43b07f90c8641001ee20a1a428f70a3d1ca828f2062d400a1e01e220659428f07ef7fc7297f5062b9fc400a39428a1061fdce419ff10e062941a201c28e057f062b7f2d04241062b418ae0629828ef0629c28f1062bc0079f8c0a2f890a1fc187d067f41aa5cad06c1972b51b0419fc061dc032d854100cb41304032d44410c8841832067e819fb060dd3adca594681060c8192f0a3a019ef0a3a8007eec28ae575061d41fe40628418a3064e018a40629428e70629828e90629c07bea9ecb7a0455b700feba40400608f2db952c163f5e3063e81fb600307ed428a8060c41fbe0a383fad95241064c440a38028e2007dc1828063cfadbd52c14e00a19428bed97eb6b0428bf001f3b720079ac1d210789019b707ec9d90193b0087637041d21078901cba4c9e09e41ee3069881f7027a069901a65075b510739d0075b81d70073f0372dca012c36d90a010db64380436d88201071ac1df97ba067c419230c19e3067b419e80a0c819e7065f419ab079c020a2fc28680a2dc1e750a2e4283e0a0b8007f9c28ad0a19828ae0c28b0)))) (cond (Nat.blt j 44) (cond (Nat.blt j 41) (cond (Nat.blt j 39) 0x550f042c1001abf67f7e20af0069c1f8186e00b86470402e591c107ee09f4186e068a018e12f42f507cfc1abe07fb0bd81ae006b840372e181061b81e7f07ed01de80dc872804206ae9cf4293d67a7bd0aa001de7075d4bbda0a19428e44c292b4428ed08292c0a188282a6f4078e4282607080283126c062c018ef0a0a005e85e40a4a5bcd9e5898a1818f000b64130418f5b64c41b05de018ed0a4ad7a819b05bf2d6ac025cc4c15b4069864ed94681077d8006381aac1df5070d020a4a0197f5300a08818770070d06e06b86a90a087b6d04241065f418686a0066ac07c18018ea5b15b0196d9a9498c707ffc0481bf607c9d6e418bffedb5490418e606381a981df0065eb2d4c86410a489ab83b658a016ba6c18e65ada96db4b065976d2c15ac01db4182f0a4a025b95b50a3e9b9028320a2e01ebb07b9dcf038818e75aa0a3f9a8029200028fb0a49428350a0c4287a6e307af018e86f462f6390028ef0618803b2d14126d060062cc18e6ec4321905884183b0a3d9b801ff4517cc282e064e0019500c10dc972805c07fec21d50201975c43b042e429200a19c2e8286807afc1eb30029230a1a4286a0a28436a58a01076f01aad07af4d0076540041be5 (cond (Nat.blt j 40) 0x42950c20107bb07b4067c06d9c1eeb742b61b041cfb1e6001fa20a2e429392bf0a2ec28b03f2063cc1e6247807d8c036e8c8107da05c28f5d4a81fe64219075d7992c1001e2e0a2b01f7a0a4d000788fb73ee6c107e881b3c07e841faf0a0ec7635078cc297306cf51a41c6f078bc18a6069a828b407b881e3b07eb81cf307cf06f82078b428a707bd0286f0003f2dd41081aa3077cc1a6a07f940077e019f907bdc1c3800fc755041ca9fc54219045845e428ef0a5a01c7a0a1a81ee8012b0296632e6b3161017901e7e06ac1a0a1ec1f6700edcb7043b6e4a010edb938043b6e52010edb958041e27dcedb9a043b6e8e010edba580428f3dcedbaa043b6d8a0100fedc3041f70fedc8690403b2e5017c296d077dd6ed15bc5be07ab8c077e8c802876621077f828f50789c1f28081fe47a90a4c41ef4067901ea7069cc2e41daf076b81e230a58429250a0ac1a74069c41a75069d80061e81fe5061ec18ee061f01fe25f95f50a4e827ad0a5a0296077c5095fd5f70a4fd78c00a3f066e0078a830a0dc031950416eb6b96e15fb7b10797b00766e66f50799006ed069cdbb1bc83b25ca016ee07500cb513040063eed93146c1b64dc1b057ac18f85f65ef5ea5bf 0x106b8428f5201c2d3330a4c804bd7ee00286406c0a3b8307ef41b6a3a307fb41e6f06db0287a3a406db81cc1e727ed0a29d2f54d949420a6e428bb5c18b2075b52a01d6122d076801b2d01c906c80281e65069981d362fb076d41d3707a941fa60c1f3707cf81ce9079dc28e0077cc4f0321d5201079944f44f81fab078a05941e680a3bc1f2b074f071406bb0789828b706aec1f2a0789c1d3b22619106cc363b2de810c28ed0a3c0b841c2626a082875079d41ff61aa07da85f0292b001def07ed84e028bc1710028a04b60a3b13f81dee07ed41d3a0a4e41d66076c402a109012e126700ddc1e3107ece632d52810a4d8afc1dae0028ae06b981ea20729828a0060077a84cc4d44d84f49076dc03b725410fed958043fb64e0107fb40372548100dc932064f2dca8144207cbd30758028ef07ed01fb30a5b55261001aef1c9fc18700003660c8100d8730046a5107ebc9f0c8c186d078b01fe50a3ac1d3c062f490a2f428a600a8724054ea1ca8107ca41d3632e073fe572dd281074a41b26daec95a076bae168107cd49ac1f34a3c982a041de60fdca380400a2e92801df400dca320539e8f2dca81a3c972a041d21edb7219041d6207ee8307bfc1cf527e)) (cond (Nat.blt j 42) 0x1337069ac29ecedb64090428f20a7d429307300a4cc192f07c8c1cea0a3ec1a750a3e800a7d429f40a7a84f32dbb12c1062f41a32068ecff428f4060801a340a3e41a75069d81cfa07a802881fb10c197e0a3f8182c061b72db90ec1061b8007ed429f00708dbd5ca428a4064e429b136507ed018e10a5984981be600297706ef1fb8d9470a49c28bb0a6b5af41aef7663e31428fb3b20a6c01fb2079f57bc28fe0c28e207b8020a7cd7ec1a6a06ae828f1003c829b86235f50a39000a3d01a70073d41a71c6521090429e40a2ec29f00a6d807b10a6ec18730a6e8183e0a7adee029e3cb6f43b0418650619c00ea8728055b0287a7b256db732109042875079815b8283e001ae0071f01fc287307b801b3a06bb019795255261e000632100401cc840126e068e81e3d077d0021cc9c107e9832a60e010a4ecfdc287b17f2019210b606488286d3320648c19fd07d9cea4ea81ff406dcc28a13ab06dd41e81ca5068c818fd0a08828f16a8714b81f7600d8630054bc60c1bae0a795f8028ad066b829bf065f428e107bc03f428bd0a3a150ad06c1068ec28e2001b3852e0c28bb3210a2f420a2ad38428f75370029bf3340688029330a3941c2e07bb428f50028bd (cond (Nat.blt j 43) 0x107c802932002a28078b41ff50a6b4292e0a6b029ec0a7ac28f707ffced000a8e0297e0a6d829e10a19428b707fb81a7f0a6dc60a8c829a70a8c41ff40c1d70006a01ee027f001bb807b841e6f0a4d1a90207be429aa06be829e1201aed06eb029a606ebcda000a4a829a80a09c20a780296d1cdb01aec06ce41bab365074fc1bae366367077f429a50029e70a7981ffa3b8001eb4fedca690429a90a8a81ebd07af8293000fcb65041ff33b707e93f18842410a6cc1ae707fda9d318ac106ccc29ba06aa909c29e20a79829a200193b064f028a736c064f41a37069cc1fa10a2ecf841eb907aec1e67072fc186c063a01a6c068b0010840410a28c19e21c2a2d0a5cc1d34076d029ab074d41bb8082a270a6902a250a7cd89c1ae60a3f41a760a4881a7e069fc1d2336e0a6c028240a6f018a3061d92061e0009f8029ea060d0186d0a7e418fc0a88c297b0a7c4a061d418770029250a6e81fbc064d029b40a5dea5ed8ac10c1a770a5e429ef36e161068e028fa068e81a7b07ff01a7c068b0dac29ad06e80297a06e8f1d798ac10018e10a7b429770a69c1f31068d01a7607fe8ce01a770a3d028fc0029300a6bc70a4a030a4b428f57bf0639c28f172e3c18e0 0x1060d82a63060d1c902a297250829770a3c428ed7a65e60036a1ce010a7eda88196b06ad819210a88029330a4b25f72d6816630029a6069a81af6064ac192d0e87218042a380a49829f806ce98ec1f2467f0a3981968753b42b0429fc975b42b041b0292b07ca420a8f19901ab306c8c293a01ed82a2163e66c0a4b4006f941be6061a02a687a5127063a01abd07b0a38c0076b402e588c1078f01bd03fb3fc0a1981ee806f9428f33fd06f9c1be807bacd9c1ef009906f8c1be4061982a667a3125063981abb0790a384006ae428bc062841aba6b14f5068941aa90a38c1abc06db41ff6a73b62b04296100c9871041ea12818630a98c3b69ce011c607dcc1abe46907ae0297b4fe4fb00c9423042a2d00c4321053d42a300a3e829ecfedc329053d41b2d67207efccac1aa6064ec29774bf0a0da9d770ec1075e14901eb8063cc00a4ac30a8b42a29073fca9400a8e81c3b2a40029e30a3841ce706b8429700a7981afd06ad018e70729c2a2d0a7cc1ef11a02a3001d7b3ed07b941ee607b9c1ee807eb4f9cda41b230a4a11881f7b0a4a429600c29630a7881ae00a7950c820a8a829e60a6c19b419360b80a3e01b3e06ad429ed0a7b829ad07bf429f1))) (cond (Nat.blt j 47) (cond (Nat.blt j 45) 0x7b2d0c641cb6e42b04ef0196c06bc01c3d065c4196e06b802a6100fe6450429a1066e81c2706b842a340a69802d949813c1da600b52130400a8b41fb806bec1aba06bc01af406cdc1aec069c41aee064841aa706bd4196007edc28a006bf2a5f2d6c106a9f2d50ca4106a9c297801be02a69062ce62d8c6810aa842a029f90029ff061d8fb4c0aaa42a270a8802aa106d802a6f069b9b9403f2d0c16a20a1818841ae6070cfed08424106d8002e484410a5d90b81aef1a0a9b652a04297a1a1074ec029d5041075ebfb695241a75b42b042a250da75180419aa075a42a300da510805bb418f6a5b631a042900063070e42a26060f80261d1c1009872704276c0a0bca76f01d982063c018e0063c42a380a8dc18e6062f0280183601ad41fef06adc1f640a5d4706c8d7e42a2606ae01f32068f81a3d068fdae81c3e0a9b0506bc41ce7070941976082a2b060ec0062e820a5b81fb507fa18b418bc001f3707d941f6107d981f3f062ec1fb162c069cc1faf6fe076541804006c8ce857c01f6a6256fa6b47e36b06286bc069b1af97f43a990e0100297a0609d79579828f40719579c28f07a95e90198029706610a09802a5cc81181ab0068d41a37060d0010c8041 (cond (Nat.blt j 46) 0x12243f706bec29bd06bf429e2781de37c0065f8506ca819f506dd42a7b06ba819aa060c41c77066b0361c860100d985204286b0a7c03fb616010a1ac2a2d1220a8b0286c001aab06ab419f0062d02a370aadc29f2062b418b15f200706dc01b2506aac19ef7260aabc2ab60aadc29f10feda780429ec15fb019785b863410286a0a0ec293c0a73218041aada7d643a041b725b8001cb43ee5ed356d81b715b7016fc1fbf07e8429b7001abf06bf829370a6ec0064d418e80a9f1ecc192b0be062c029360a1902aaf076882ab0002a25077982a260a8f4a0a9a02aac0819240a9ec192000206d9c1abc06bec29340a6e0006bec1aa106a801aa2067941aa306d0aa9427e3063f9bcc1aa506bf41b6b06ab01ae306ab41aa806aa81ab006ac41ab206acc063d075cc407dec2074a4194293207e981be4002075fc1ab506ad829a706b8829a50a1881bad06cc81ae106da0f981afb141afa06da41b6b001a330c1ae006cc41afa06d9cf941af906da8406da00064f829ae067f81aa20a0a0021d4d81068841af80a9dc1af766c063ec1b2f06d94f8c1b6800cb213041b65001aae0819a607eec1ab40a4b81b3f06ef81af4069f41af600b202a24066f72db992c11eb 0x50d16a41fec07fa800ac8828230abbc2afa0a7802afc070981bb206e9c1bb306ec6a5b2d6c107fa01fea0029fd0be07cf870ac802a660a1942a7e0a8ec2aa9065fc28220a4b41b6207ce41b7607abc2a3806df41b670a9fc19b20a9b020a3a02a6f06edc2aa30abe850a3982af8070919e41ba50720a9cc1fe70a0a000a28b2db94ac1082a7106e8c1c220a3910dc2aa10a9b8007ef0286a06ef81fe406f815da9d2d4ac1cb6fe5b041bb21fe002fc2a430a1981b77066c41b7007dd0287207ff16c428770a1d02065e42ae9072d4286736d0a7bc1ff7016c96b8600287e06fac29e60a0e02aa00a0e50941bbd1440a9b828fa072cc287b0aa9029b272b0a1e01be607ee41b3f0a8c019aa0aaa55e029b606ff01b7d00b6540042a6a42807f801fbe07ffc2ae923a0aabed9770ac107eb01fea57a0029f60ab943065d000ab801db633c0129829f90ab8c2ae20a1d8ff7b2d8ca410a8d4190fe03f69ce010a8d41fb87240a0f81b380a9929f6d9681066881b750a75438042aa00a6b40067f02967067f429c19fe075fcbe12841f790660a7bc2ae8402cc2a76062b81ccf2028a10c2a7f081b2c067d82abd0aaf829f434006dd819ab0a4066b429f30aaf42abc)) (cond (Nat.blt j 49) (cond (Nat.blt j 48) 0x41ae7070ec1c3f07198032d48410719c1c625fd071902ab80a2801c7e001c6b0a1f81c6c071b400ad842b32381c360a3a82a310a28c2aeb0acbc28a40accc29fd7f50acd41c310a091794b0abec2b370a8841c67b954329041c3d0ed9548042071a0287b071a41c6a001ca206b841c350c1a82ab3471071e41c210a1eed4b042c16fe7ea732733001c612fba9dc65a04031840c183a952a05f9a54b706c1001fef27e643c10b06d8b706c17e2002867071b028a80a2881c786630a2acd3070aca1dcd7d81fe70a0d42963182b220a7c20ea5ca81081c7207ebc28b20a0ac29f25f25ed071b82aa8001c73071ded8b042c1972dc1b05ef4007eb01a3707eac1fa5002a310ac802b2a0a8e98819ec2afc0aca69765d28107ea81a3507ea46941fa3071ca176d9281b987219041968f61ca81071c8007ff02a205e80719005e806e80282c5ea5e90abf17b17ac1c705ed001dbe00762100429d88601681b7b0a5f8196300b642405dc81eb2067b82ab106984287b06df4707fc01bb34310a0ad0c19fc1c02aee6fd06ed00372094152307fe82af008283606e88283506dec2af45bc3400a2a829f26be4430abcdacc2af40abd818710abe029e2070a01ba9382a595201 0x428f02c28786e706bdc286c0a9c01cb50a0e82868072d03c1ba02a6706bb1ba82a194e016e8002b790ab802af70c1ae2071d02aec0a0e01cb20ee0a98c1ba50a4801c6b0ac881b2006dfc1abf06ee02072ec1c6e071e95071e01c7601f883071fc4072801ab7077f01dbf06cbccd81b2d002a6306ba067e1b983219041af806b9829ec07484021cc981066901df90a4c0306db41eb9069941afb0adb09f4025d4d4106b801aec002afc06be81c7a06bd81b792a506be41e3727c00283a072d01c6606bcddf41e290a39c032d084106ee060abe82b3e7e615fdc1abd06ae41b25b965329041b7606cfc1b260d86538041b3a06d8436994e0106d881ae506d901b63001e3172106b981ab8072cc1b7306af41ae9072d01c6506ba01c6606c94006d901bae06ad01abb06ee81abc0a1d41a75001bbf0a78819a7242b6b0aac828b00aba4286c0ad8c2b2f0a1b429780718c2b6506f84286e07be82b6418287c077fc1ca10a2dc287b0dc9748041a66072b0183f067a41834eafcb7a0430a1c8286f0a3901fe3072981ca7072b363a9d681072b01caf072c000a4e42872072818900070e41c380ab941cac0a3f01cad0abbc2b330a8901c6a141c61071881c640c1ca8) (cond (Nat.blt j 50) 0x108ae019f70aea82bb1064a8db01834002b66081927060d81cee0add0192a060f01b6a001cac06490a8c183a0adcc183406da02aa987dcb5a041c2a06da0192606da8193e03150c8241072e8193b0ad9c1835064f1dc0b880073c81ca406cc41ca57bb0a494c0a2942ba400ed9740429290ed753804206bdc1ca90ac84286d0739c1bb5071bc1caf0a9e01c1db5da01839060c818fb770060c400a9e41afe0c1af8754dc2b041b7606be0006bec1a6577c77d063ec183676f0818fc1818f807395d80287c001af60ea965805fa81e6d06dfddf428a677ca87ec6b043faa0e0101776e063dddc4d063cdfa1f81bddfb02b727700a981dbc07720acf41838065b01af406bd41a3f77606ab9ddc18f50acd818300a1ec4e01bc1cbf97db65a05d9828710609c18230f9063d42a70002aa40adf42b7c0ac8849cb0adc82b730aab59cc2b6f0a9c41af10a9b41af200cb541041af21c18720ade40365cc814ad065a83721ce0100d763005aedaf02073841c736ac06aa1b94287c0a6b428700a9d1ea81cb90a0f81cb83c3d1bb01afb0a9adbb80064881b3b23d062882829062b2dd4c86410a1e81e610608c1af100206bf81ca30a7c81934001c6f6a806bf02ec1aa4 0x100000003c1000001f0400000bc1000003f04000017c1000006f04000023c100000af0400002fc1b98760906e61d8641b98762906e61d8e41b987649040261d8c100987650661eddac1987b86b0661ee9ac1db9876907ae61da41fb987690402e61cc100b987504032e5841000007f0402ea600100ba982040325d84100c986104032e984100ba87704032ea54100dba950403aea54117600b96270429bf4e40a6a4032189c156f0dcb9180429b90a0ec1d380a9995c01d3a074ec28630b107285ea41cfeb62c51b05f9c1cef072b818f00ae809b02af800dc865042ba2073bc1b41ae406b942a3006b981ae7079a0f8419f5541869061a02baf0aea5fd02bb700ed984059d8186a0a19c2bb4075e82b3e1c1b380610a8b018630758418819e55c1ba7060fc1e3a0a5c49d42ba4065b818f40a184192326b064e050aa881927))))))

theorem ok : empty (outer blk 51 700 52 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H4]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 51 700 52 CC8.ok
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
