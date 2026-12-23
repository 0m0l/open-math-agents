import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1

-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H4.R1.H1.R1.H3: part 3 of the decision list in reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H4.R1.H1.R1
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,true)],[(564,true)],[(1724,false),(1400,false)],[(1724,false)],[(3021,true)]]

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
  (cond (Nat.blt j 14) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x1a96dc2b0612a58e810021d08201217420a06e61d0e410600730087546041d0c8201074321806d932cec1b64c32b042ef2cc84241edc3209041fa61eccac1964b32b06d5370ec1879654a042a1c860187a964a06a5b6d6c100010c8001004210106e5d08241142ba62d952810710087544059508424106000506f106077232d4c8241265d2d4ec170000cb655041ac1d9506010765428072d504241421530b0661ed52c1580cb6430906e5d0c241452001c6a5f192c1680427630a057097421804006efcb630904eedfcbaa043fb2e6010fed98807fb18c241d97ec6b04007aeda976907b2d90e41987b64b0421d0ca010874218065d2d8ec1ecb63090461c2a5c860197b642a040421760b05755a217630a050858c2c1edc643904021c840100cb64305c98b642a04007543280421d50a01cb6543905c02e61d5241080b97520906e5d50e410875218048550c281010b9753090400087420042a5d0a010a9842806a772de81a97dc6b07b718c24100cb63306dd318ec1984b63b0662dd0a81218430a042a608601001d94ca010875328072d94c241987b65b0400db732806936dce81321760b04290c8601003b6a16010fda858076bb2e681dafec9a07fb2d8241 (cond (Nat.blt j 2) 0x1b987429065d2ccac1974b62b065d2d4ac10f6133cb62109045c8032d8d410e20843218045fc1d8c8601cb6320907b2d8ca41edc632907f2d8ca41121dafcb9a041f2e5d4ca412c1d948201b9865290500e86508042a1942010dc650804032d95c1085b4e4524d45429d607d5d80a106207c65a6dc0a375e7c180184007807906806987eda6a041e80194c141441ec2901801840132105a5d2d94a8113300652130400e1cb65209072d4842410765218040006520405b1610bc126cb65329042a1952010e86548041d94c601749653a072d4c4241b53c21b04010c4001073fec2109041a259770ac1b63ec2b041a8b0650ea8748043ea1d201a8ed96a06a3fada81068feb2109043fb69201a8fed6a07597acac1a4d653a04075e84a653a0418699770ac1063e8fda6a043fa1d2010135021d4820108753080421d4c6014c025d48c1006530105352d8f082c184a753a056fedc209069d770ac15d9a95dc2b043f69d20165d2a54e815d4e588681001d4c8201b9875390421d506010e87548042a1d5201415320a06a1f71ac10874108043f6a12010feda88065d2d86c1974b21b05d2588681edfcb9a04032d854100cb211061fb65a81edc21090658f70ac1 0x10b41e80b80bcecb3209041d8c8201002a87d870052101047d02a5d46010a975280545d0c281521760b045ad500014841411234c5a46ec5ac5b085d0c2810781e700cb6450402d90cc1b64c43b045a45ac6f07881f05b43aa5d6011700e87218044c44d01c84e01d25f6cca810781c1d908601cb42109041d65f6d0a81072fedb43904587edb6a040161165163fc32109045a2d9370ec1edbfc3b06a7b6da81006a86b07b01f003190c4106d0dc97580402a5d5010a9521804e0a87418042a1d0a01b9741090448e5d3086c1070071425d32cac1fcb2109044984cc1c40370c941974dc2b0419151d886816c295042010fea54dc3b043fb69601010307b03dc3b6a0a01ba8543905300a98220462021508601176547632a065d30cac106bfedc329043d11400b63c30b0459900f23ce005dc5e05cc5f0c0f134e48f4400e9a87db6b045dc6b8190036d8d41178060db32109044645d05b00085430804f0fc5c5a830e41731aa17517295b642a0401ba0e5a85b64b07fb710e41fcb6439043983b65d601974dc3b07fb70c24100c6303050870c2c116797dc42a045880173975b32b04150c86010ee005a42a5d5201009875706e6150e410f307642080438001d0c901)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x4700321050594c842412bb975b63b065d72cec12720ab521630b044cca9401601611632b1a84b63b0571e960b880fecb62904b865d6d8ac12a0f65210905486d82c1ecbf65b04372d4a01008afb2d94e41ecb652907fb2d9641ecb6509041d94c2012a813a217650a07b2d4c241ecb52090498261ed4ac10098727047cfb6a1da41184b2612d4ec1a84b53b04372612011b3ec9876904aac0321650b0794c8424198b632a072db94ec1000261d1c100b9741047e81a03b6a62010da980804036a608198b430a0492291b906f1f522800b5437048983948d06e6d4c842411ff1fefec6439046e49bc7fc8846ec365c86010d8721806a5eccac1505ba9653905c1ba2311e323326e006baea5d0e411e52220da9758049843c5922e1bb1aa0ed0ee0ef1b20f00f20f31230f40f50f70fa1f71f60fbfec6329047dcc17426a0753218047908b84a83619520112c12d12f404c4036a590130369952010ed8748043f61d201a65ec2b0763aa5a81d8fea6a07abf2e681005a8361d5201d87ec6b061f6a5a810fed84806ea58ca41ba965290613658e810fd105a048059b2d8c42410e50065313044cc016816916a16c16dd96ec2b043f401fa1f90ab12e006d8423b1e20b2 0x198dcb7a0403b718c138600cb6530596bb1bf96c100dc6550438c7ec8a8c9019c19802e5c84106806b36c00da82ac99cb30dace3d044a912b73c21b040ed9876904036610810fd9848044ac03f6e501128d8ecb7a043e803fb1941a4dc63a04b3610a223efe65329076df996c1d97e65b04cfceb73c62b07b718824100dc625054c5882c12740873108065cf086c103b6d94241edb6529076dbf96c10ab1e31f238bb07bf65f94ac1973b52b069365ce8100c918323a97dc5b07b7194a41edc650907fb7196411b7dc6fe5b046e87a42883fb6e6011fb320a97c63b06a5318ec1fe5210907b71482412fe097321806dcf14ac10a9841804c90021d0481db7e52b0505d9428194b721a042a50420101900a976504ab6ea5d4e41a97b65b06a5f196c10da98280436a612010a2105f82bc1d06e002d4c941849653a046c02f469002f818bc4b8419bf2d94e41b65cb3b0485d4c28127d27c238fec6539049f42889fc2800c532109041c7d4c84241a97c53b04365cca01101bc1b4183f2d94241276275fec6509049d89e002be06dcb6f53b049cc9cbb1bd4ec12732750036a5d2012b500a974404bb09f82a50ca010a942180522e194b653a0652d94a811ec6c9) (cond (Nat.blt j 6) 0x1a7edb6a047f403f30fa3203e41310a9732804eb44ca5ed94e811331353ef136975c63b044d8cdc9a4eef194842411363793e42fe97dc65a04c81832400010c8481273094321804fc09cc2f03aa5d20100a97420449c4a563bf27327500b632506d8f0cac12723732741a826c07717e0fea7480401d884010a762180435d8860110f8c494bc09f4bc8eb8bd43b6a02013ab2f8225a8b650a04b30aec033b20bc8ac4db4bbcdbcbb4cb40365d0810af2e913900d7647045d89ec3fb5920127e27b2a12b1d65ec2b04a94a8c29661ed4ec10a873180402ef1fc6a9fb65a810ed9748065d770ec113316e0e127727312c0e2274b53c20b049fcadc0987b63b04eae616d8ec10fb0f70873218042bc4c0214c86010eda84805118188291f2be40b9439bf2d94a41cb6fc5b044909aff14842412f9987c52b0403aa0ec2b72b953fb718a41fedc609065d718ac1975c60b04dc4861d42810f2521c60b04dff2dfd96c1edcf65b04ae263714a810ed9848040076270a4d873a069372ce81a4db63a04becb876904372e120184b321a072cf94ac118de02e8a96a372de81ecb7529072df996c1360e65210904019e7c3a88888c48b81b43b41a4b80a8802fe2cbfe61f71ac1 0x4365d4a0142f2b514ad01ea1765d2812f80fed858042b88d888c03fc1fa4650a80a926607600765200403300076530061e594e810a9753804365d4e0110583fb65da410fa43e0eb1f317600edba404bc06004fc52ef0b817416600a9844045c4fe2a5f6dac143a4393783371311320fb0f41bd418650a04bd05805a058859d19859404681e7083d10e07b45b45d8000dcb66044d891e4218650a047950f002bd00b975104025d51414211621e70724621a106c0f13b94230a7654804813436f187807ac28c2a1cca01008732404da8a8c4bf6db94ec11b11bc1be0087212050d00435425167edc653904df8d98e80d90e90d8459c012b0e642a42706d06e1740653f11766cb94bd0bc4500edb9404daffb6d964116b1621b64310db63280459c5b400b307c0ed982806612d4ac197dc63a043a108601c6321090403a1d1011b0204fc5825f714e81edcf53b07fb71424100c650304c87142c117e97dc32a04ef804223f294b532a06d9714ec1fedc5390423ba3be13226706d276025f714a8197db52a054870c2c1fedb539049c4888900ae002d9494106eb65c32b04014c80c127eb6c532a046e4cbbb70c86411fe3f44c032d4dc144182d9770ec13ad33c1f5))) (cond (Nat.blt j 10) (cond (Nat.blt j 8) 0x103fb71da410a3edafb9b05f3a91761774f400cb623045ac1b93d661ed8ac116c095421805400da973053b42c45ed72652dd4e8111330e565771ce8106c06b00c73250565c00dc754804021d5001753c62b041985905880b75c60b06dd718ac116c0975218053a88f05b05b85bc000754250472e4a9dc75a0482fb0a95318042a614e01214e1c86812403642f62bd754c63b05b2be2f647fb661a4198dc75a043b6552015e5771ca81548721a05c87182c1005c2e1f71ac14b30a9741804ce8bb01ccaccad4d00753230473690f660fccd8802150d4132e2f4537621a058085310805a2a47401d8c4013bb0a9731805a0084af2202c4e04a4bbcfb41baa365d68133bfcb8769042a148601985b62b04c1890048c294c860130482552d8ec1a54b63b042a615201282a5506010eda54806152d8ec1548321a04f82976e0e810dcb85807f2e0ca4100cc8cbc2fcef0cac3b6616012f72bd3230854108042a150601417320a0505d8828185a973a065cf70ac1b62c20b04e8002261a7428475329004bcfdce4791ee00b6535046a46a819509c4ac6b032f5460007654004bd8646e429223427425006f2d8c842413bf0a7632804f8074244260d9742804365d5201 (cond (Nat.blt j 9) 0x1122985c62b04016c4384001d50dc10e00e6754b63b04f8c28c1d0e88372dd60142f0f8143dc00dcb83806936e0e8122d4785b00002a1d5010d6b8c87fb2dda412ec012d51d2a371d681a8dcb5a0450712400f406f07a00985430403fa0ab52f5713c3c51bd5d521eda4d983a04d4d00663d43745854838c372506010e394b621a057edb620905500ff81e01b260ed8ac106c063a4db53a049e81b41b0023022622700eda95043fb652013ff56b46500dc94206536e0e8178fb81fc02dd5001a97fe6b0438c372d52011be1e00c01d4c9c10cd94e48007522402dd718ec1502c436dd52010085312042c3b6dcca410a9831804422c0e7317620a049a652dcc6810253188681983c62b04994d00181422507294db73a041a36df98ac12098612dc86812611e525e005e485d84281007521005a3bb7184241b75c61b04d061414c9d82c138d84b521a048e86f9060c828158006906f32c44d3b307198dcb5a040215008100854120771ff9ac1547620a05505d82c13671f4232fe6210906d4f18ac194b521a076d798ac194db53a0400a98528041ec02a615010085321041f01e81fccf861401760953218045cea5718ec107607707907a33b07cedc621906e0f18ac1 0x1cb7e63b042942902150c601458d58cd8dcc86d82c1ecbf63b04372cca01012c9783fb2d8e414695e44685753165376300dc9858058c4e9c02622630063213043718ca0100cb637055aa61accac156b0086212055b97f14c262d94a813a45324ba5eba75b32b0456285f35b616233d47b417630a04c850d82905ed485a974a052625cb6fe3b052a400fda9880436a6060132374cda62d886813aa3a85a700ec6330403b18d41ec3210904c0064213054ea616d92c14334340da75480662dd5281da7fe6b06dd70cac100fe6350767b2de81fe32109072db8cac1016ac37190a0157b378575007f51891bc7f97b51c0ca40194c9c10e82beedb876904d5bc47046f1ffedb6329055c4010c8101469987db6b04de95c15c8365d060116e3fa145804fea36d96814a91604f33ab5ea1292fe0d9731806ea5cca41010f05b036a6160116c5e63a14ae3f8a5d874a048fcfd6e61cca4113a008a04ad6caa52d8ec12290bf0a9840804ad8b883ea612013362b606223860f0c8a08984a8021d508112c12d3ee12f43b23c7d6fda4a70095a94313aa2cfb4eb0c43a973b62b0425605bd4a52742a436b5630003b2d9412383fb194ca41ec62109044a4be2a37196811250fc)) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x16bb517630a0578d3b02a54420133a95b721a06dd30cac1db7e32b04d00be89c49c8021cc8810a9832806e60c424100873160516b15ba4e3332b75c64b0480b5548732a045fc680021d48010a95428051ec7d52cc2950c60195b732a041c49d81c99e4aa5db74a0401f348bbd50dd82c10a85318040214c901637a8db75a058912f001d509c14bc47206b0085212076df98ec16742404223a10bc4233b598b630a0473fb0a5624a97b63b059ac19c83ac1b01e70aa28032dccc128d2cc000371d9413230dc7328057fc1b53dc5dd63fb07937b37c0b63af07398b732a0402a5d8c1441f82150ca012e9d6d8ec13f21bf26279f0da954806a56d8ec10d953280440e11a50e2d9ec75a05dec7f63b057d40174078077c75e63b043f76bb2de8115c67175b018ed3b874a61f11710755f45ee0b63ac00c6327058be9d70cac1075072077074704db6bfb1e81c75e62b0405f20d7b0062006d47f5fa5fc1ea5e8017f863ed0d7b47a4063162e4b946b43226c0076420057dd0cc02e5cc41b9731090402d909414681d9895ad1d15a002a1d10127f0a8421804a96612d8ac14bfa5d984a051d82950860100b2a195b632a047df98c84241f632109054ff25f98ec1 0x172098dc32a053edcf63b043d006f85a8fedc639059a0ec5bd4bc52a8489aabfb69da4146712f6eb12200fd82b0af8ec403f719416bcedb64390403f6d841615e08a42b49bca6f25a2063b6fed3a0418de6626b7ed32109044984bd98e616ccac12e1db6e32b05bcc3e50fdb8d49d8c2810edd74cac112844e9dba5a8d1fc3f43f90802c83fc0125206b0fcc1a5061482813f63f700298d8848896e61652d8ca814766ed218530a072dd4c2411200db890c0400b8c2fc6943fea6dd52811a56e0076428531a0652dcca8142c011d03c91d43ccfd0fd403f6e9010fb07498b631a051b43e7f98c42416bd0b9fdb7539042800372dd8100b36b13e23eb83210905b7063322a92aa7423ed1280744680f20b40760b713a13b00207506513967d13a0645235f55246740b32f20b60a9003c14c46ec2f216dcca8185b632a051802c02c42ccda9ba1b99ba82d42d82dc06b55655686760b8dc6fe3b058953fd9e83cd89ca998adae59fd99090ec52d304882e216dc868143dcb7e32b05b98d99b90066741ac5585593b6d8c241db6ec3b07b1bf8ec15ff4f96740e40ed6212a06256b367963e5f70a54208042150820109542080438ea56d92c10a98518043dc021d4481) (cond (Nat.blt j 13) 0x421084201742b61b0509d9468100cb61307fb7186411cdc0fa0da9ad3fb6d8641fcb610907f2d946410db653805de94c9842c177703f18c8241632c10b0403f2d941fedc10905aa8ef8e9e5f6d8e81c65421906d97706c1a8b654a0404f50098743043725d201097432804cb4032a5dc100c987104025d95c1009875304026194c12ec1a076b0032103052a50c5d82c1180150c8814a8006543505292a6d952810a9431804073e531760b041849843b80321cdc1c832109042d02d560dccd78d799d6a457e3ed6a608981cc5cb94c9be14d15f4585d90aa99b0195aa8ae5be59cdb9c04e54651a06e70fe5ad0002d90d413a82ff3200b30938d18c5f9b943a92f85a04ac3b121b01b1008f0800cb7370450ea2a90ba6f257857932c12927258d26d53f4c2a54ca0100fcb3504ebd9b257718e812720058968c8b48b9cec2c198d4ad43ad5633dcc7182c1122124443006a4ef06a1ce44996840184942550c60113e07d229528731a054f82badcf182c118861cc2816637282a928027d2660dc7528049814894e82aa5770ca81cb7f63b049998fc05a42b42350975428048cc2e0af89e860ba376136212c1be9bec73a01bd321c60b05d4f182c11356156a43a6465 0x1068b9732190401d8c801327651a0480dcb738052d1fd9ccad86c167e0a44c29550dce02a029c1822327610a05cb9c4ab56a473011a994a197dcb5a050c9fdf2d4c86414d9581982a5c0ab75e00032dd5c1cb7321904b4f047307e4ae2ff07d732c61b05fe8da0031d0d4100c753505ca9dc74a06d4b186c153553794dc73a04bf41a819caf650ad86c1328751a041c85a8f926371ce8147301285f954bd9b54c0ecc025d4d4100b75370401d4c88115c910e0746f190855ac031d8c01c653219047732c10b05307824b28007046852b061010cc3b660e014693fb56500c653504210c820138c9d94281b65c10b072d944241070327510a065d7706c10021cc82013a4135136008532604214842015c36ec557eaa2d8ca81002ed2c10cde46e2bf752c61b05eea62d94e813908c47b7753c61b049ba52dd4a811e70ea4f77a90eb014cb186c1f6532090403150d41432a9dc54a04ea263714e814f03a143294dc53a045805ec3b650a01b73c61b04d429731a0403786e2363fedb76904cdc9893c10a5ea7d94c864101df5ae1de9894ee0fec536b4f21c829237b3f36bf3d09daf6542190400dcb74805de50c1ddd888ed4fe001d5088174b632a053a53b40210c901)))) (cond (Nat.blt j 21) (cond (Nat.blt j 17) (cond (Nat.blt j 15) 0x1db7e53b072df94ec1064062a5dc40061fc39cb061f405e36fa061c863343352ae1b1061c0ba17f4021d088132e086c86b08958018706c109d8428113d3627260f186c101c90ca9b632a064ad8c6810a92108040532631b0418018c3f262dd4e814ff061f1e95d91e88633a061a8958006d06e06f327631a0401cc84c106107600b743504bfcc85c42eedc631904197b6d88641061b4eec2c5606d334edb6109041cedcb186c10760818747fc5a96e75aa42d07c5ac4f707e68077c73b3018680085322041c8bfc780dd6a71d5281278983b61b04cdc1839fe63219045094210804b462a4db52a076d798ec1005d81bc4902a508201428310a0402c217236757e00c981b06d4298d520a4db72a06a36dd2810a42108042a10ca01428751a041831060ac0094320804c0853208055dd4c9d86c110cf53dd3841838060f9c980060a15c9ac15ccfd819419c228b10183d25c952e40060cd5d1d83994c86417614be764060ec01c1bc183a07076311d81cf8039384f0b2110ecb610904bd8183876173e73cb98751904182e06d06c001a0290c8201575060916ad39d6b17c84060b3b2d94641edb65190418334af6fb017b1cd939d2cffb2d8641739060c8032932a333 (cond (Nat.blt j 16) 0x40063e05817fc186c062f1293995086411705b95a35750628c18a2ec7f65b0418a306297b18c8641063b0eac1bc18f317dfec6109045d9d0b186c1120d9ec74a0436a50a010d94328057a4016a00dcb7404fe82061ec18791ef2fd28a845bc5b85d05cc18ee136063b05d8010332147847962316eba97519044ac4a800e163f16c1c82fc2aa0a6240063a84c97c4183e062b91d858cbf85063a262d4ca8127c2f82fa0a4cb5e63b04a88de8a9d50ad86c10e0005b82e0598a0da742804371d0a0124bd58cc1fca8f1d398ec1002f16e41c449129d2a08e021c842012382c4f018b456b062c9cf5fcd89818eaecb6219046063804a018be0af137168c97e65b042c65cad86c113e532b61b044f0372d4e01158adfb418e60018360b162f404f3b2d44241139972b51b0612a5ca812a37e9637063898e0068194032dd541615a50f1de818b32499018aa7e52650629d395fa05fc9f018bf0acecb73190403b2d4c157b2cc864113457bfe53109044c403fad541a84b32b076bfae6817e0016edc65190558968568c18a40765108050dd94681edc510907f94c8641b72c51b0471290db742804ba9b742a046061e11061fa4adcc681084310804c5d9428101e0681b7 0x5eb44e4197b065a97e059019645f928053043812607f943b61b04150c420100731030447a96ea065dccdd7d3b2dc42411345f4842b71b041964064f806e9772d2812a10ad86c1b42c61b050e0193a123065836d398ec16e976d0a810a52108040529573061cdb80ca9dfcb93b6dcc6412eb62b0fe0063103050c90a69771d28106f004f00218c88126e32e1a46e30e8a5b632a061ed8ca8152b5222b4095210804372a0a016640fa98280437260a010e400b983104389462f3730c19296765677660f82b50be4a90ed2ea973b61b04d948a50c000639c192a3e70eda52805dc90d02f48064b4192700854200612d8ca81a85c62b06976e128100a9856042950ca012ac4a000533c4274282aa26f528431a04c527610a052947a0fcee0f186c12c02bc1d50dd86c13a90a6b54c63b047a898436d50a0192b531a0439004274282b4762060d06a02b55f82b033332b70a85428050f8e8c03fc3fd1f50a95208047c14a0c428100cb90f0ac90e80063890b11c95b9e6a83266280da9838058a1aa58ed2d9a88cb818f62af2a913917c17d40032dd4c1196c02062a818a81fe1a3645f80083c83062a000f817c631063d018aa063c87004e3fb194641062a12958bce138)) (cond (Nat.blt j 19) (cond (Nat.blt j 18) 0x40372d58100da7540437150a01da7ec6b04fc03ac5e82e315398ec1daecb5a076bfb168143900b6b25a75734bd292e858c8f92fc19b223d1e822d24db42b4fa52d14dc5066b419b398dc74a043a1d0f186c195b742a042b01f40a84b62b04e6802a611812285dbd028478696dcca811bb014913b4cc13a00662066994b9f80f80cbcd9148c03ec14183cfc63219042f198019a423c3ffdb7ec6b0419a07bd066e32dd0864132b4ff3600a03bc32e52a7e906390000c64350419a3462192bc88aa76dd681a9db74a04c9dba53eccf153b87f9066c45bc5c419a2065f10a1cc681098e418b852556e062fc6a53d48b98c0184056722b22c1fb1b506046962f1fa4f4062f804002a61d81064dc197a561062e1f852944e80372a001a87c62b04232010047c0703b1065d4cd4280197b4bd42242347307c07aa9b542a044b400704ef0720fa985804de8bf50c53c44ec1c8b3205e97721281327085fc1d0bf81f80465133842c61b056065bc0210c801065d0bcc48c3070952b61b048dc1e81ec07d695b432a0544c0065a5ad9e99adcbd402e50c414e8329069054320804e91f951bcdc1bd82065f818a806680197f3f30120073215045d04a5dc64a06a3719281 0x49e25d7712c1527631a04182701ca58c681972b31b07fb6cc641964db3b06a5b6cec185a964a0402f100b8633059dc19bc066f419bfa74b63b04af0affb721da41129067b91f17aa9d6d92c11f218a851f5add1f0ee03e02c48434061d4746a4205a23819f97a6067dca98aa040c1a2f43a068b69765d2816af061817a8193b2252aa007d87f48901a2e5e9068b0193300a993a96c888c361cca015e76e06ac1fb068a81a2c01a0542108049fc6f07980150c901061809f57f00290c90156f767067d919dca1df5df834fd1a62826f55ea5202a153b67f5330ff2e8571527379225010e0801ab019f067d060a8b547210a05066d064a97811dc8853985b73b055b40366148156f57267f56506694192f063a96a293718a8167b7bcfec62190405b54f51aa754c62b0661f18ac11342599875674ee36f854b62b04af42a55020156b195208428153d4b8b82c61b047de936e0a81063813c419254f852c00ff18f51852f06232547610a051b11b52d13bd2f47e018be1a81aa1ab0019f5672ecb7219051a159019f5854b72b0418fb53d7666394660a85328040542761b042a0018c854131dbcfb5bbd0a9c8d5fa62d50a813f3376377537edb54390436950a01) (cond (Nat.blt j 20) 0x1069f41a20064ac1a27cb54209041a2b068fc1a246af97db54a065b6d52810760a96428041e41e81f41ec0673062b0e07631080453250642019fa068872d508641068941a39067906b64c53b0418ac6a3063e2db7152812000ed1f3b62dc1b04b32e01e542631b041a70066f802d95001067c819f75302a100cb531041a7a67c6a9063c55542c30b041ba5f71528106800cb63c51b04d326fedc51904db32c10b04182db714e81061fa612ccac1532c10b041a272f3069c5a801a74067a01a72542630b05af819b26bdb974219040067b81a330018b10712c1a79069dc19a24818e0458f018751d088eed3068e942b40619418e27ed8f706c1b63c61b06d8f0c6c12fafedc31904031840c1062f87c41a3c011e018a85418720fc062f81834b31c30b06ccb0c2c16aa16ccac150aad558183c0019f843f1a7ecb63190419f8975b64b0509d8c681067dc1870060e01a344bb25d0e412a6069b2a16d8ac1069a40563062c01a6700a98520493f13aa0085424041a28007543304a84183231d4acc6c10609bf2d8c64139c8c1971062b65cf706c1974db3b04b981a2ab63c10b0419bf011941875062a32d90c641065b03a0196f06080685a972a043b65ca01 0x1fec321905da01a36067d5eb81a31181b241c80653019e8d65ec3b0405018a100d984405ef018a100d96400418e676432e61d4a4106bfc1d484201cb6521905e06784186f06c9a63b2de817ba067b43fa61201a4d872a0693594a8100feb94041a61d65eb3b07facc86410018b806889ecc1a244ee068981aff01ae5ae83a1cca01068888cc290196f0a3101a2506bf01aa54ec2340af26106a981aa7082c4dc84f92f81a24061c81afd061cc006b8c1aa7061e41a6b07400b5323041a6506bb81863017cdd8802a61081069fedb639051062e02882d1ed828c1a24973b51b041a26fedb51905836b15cd81ec4b987419041a7e0074310042d40069f4601cce5f6d968197db53a041d4c420118006ad41a23068f5094c4281b97531904306b88ca81ae00065323040068ef2d94c6412e206af00646067d0192ffcb621907f2cc4241069bc49c1a7033b07a7950acc6c106ab01a2f56d068d1fa7f2d4c241060c00067c87069b01a6d14ce01ddb06aa81a2d068ca5f6d9281068cc294aec2a42a81ab50ab965db3b042b02a595201008985edb321905e0a9361187007064210804cc419f8223849632a05aedba96dc3b04cf612a58a81962dc1b04006b3f2d908641))) (cond (Nat.blt j 24) (cond (Nat.blt j 22) 0x4ebc196013a005b019ab06799e66d4c2601b6a069dc1a797bc07c3fb0ec3e95350e90ae541aa00b664006b901b2e0aa068b41841877068ac1a2c067d81a7f7ea0ed98080662c84281181ebfb6c86411019e71243e50f20b600db325044e82c02bc1a7e068cc1a3e281a3d0649a9976cec12cc0190bf06b8c19740c4069c8a8c1a740ab004602f81ae2065cc3a1d0a010087424041a6f2a0069c42e80067803f4ef94a82bed8b0c6c10f376a0af0658ea3b6da81068d803faa101068d018fda65dc3b0403aa59010ea65480400648802d8c4c10eb0fd0ec067901a6d7b80be0c193c0edb658041a62077069801c8073912806e77f06ad819fd075410804400b9651041b330ed9658041aa7068fc1a81a610e10698cec41f8006bd81c819f50054311041b01d0c4201068e41a70068ec19c1a68749632a041e048c1e40060902063dc3a41b36068fdedc1a3a068dc1b2d06906e00306bf41d084201062c82b41a7f06a981b029c19ef06aac187d064f01b34068e81a3d013bc19ab0e83a92f00c1abc069c01ab606ccc7068f019fb7b4067dc1a37301b2a341aef381ad2067bae6194e411c19eb067ec000b96410464f20b32bb26800cb32304036d908106ac41b2e (cond (Nat.blt j 23) 0x10711bb16a06e84a062c41b670819a417606106f8d7b81aec067d41864067ac5a41806d9490013417706f0c1b6c5e70d874280419e91e006b9dd9c5cc1876001b694bb12c06d8c1be006006ba419f2061841a43ea1d6011a506aa09ca976d8a81a5d642a041df593b0ec1fec31090406b406885577d060c9cb6e61086414c5b81981ba15be06cc41a21125068f5969106bc4e181bb8060e82a1d42010ea8758065d6cc2c107100cb3030419b40688002019b00edb62805b5803a1d50106c527430a041aa00e85208044f216990a81a64dc3b040066b04ec19f82e413d06bb4006684197800a97520419631710fea75804f95eb92a419a913a067d4000874260419b07cafc1aae066901ba6136001968132144cc1b320c8c01b68067f019f04e9067c4406dbc014196706716317006acdbe4406cc401d0c4c122e06d9819fa067b939c59109cc428106db0006aec1b2d06c165004dcf381b2c067a83b81a2606abc2a190a010e8642805bcc62d1fcaba964390438c1aaf069903fa1d601681a6d064da9936cec16c3a990a0100ed8021d49811602b10e87528042a1d4a01139069f81b770216590a814751610ba00197d30d069ecab01b7312e136013f44b81b35 0x1068f87f86b06ec9c018671b00a0407915a12a8e8c6cc03a0068b42f02f41bf5201b2b06884cf0a0708c5068f46cd6b82cb2dd50e411af0edb758046bedd370ec1001a741a8172004a91b4706fa03b4180dec1a280b70b8371065f81b70fed8769043b610a0106c90cd7f2dd0e4100da842041b29081bb6069bc68c2f04d8006ee41a330a707a5a40bc06ef07941a641ba00506ee01a321f2075264464fcb7319065d6dd2c106c95dac1a61985b74b046d54e51ecdd0690006ec01a6917d6a40fa060cc2d86ac2951b02ec1bed06be8706bf3f2dd4e41060f81b220fe1380bb0018e22c1bae0699dbdc5edeb4fc03e018313ee06fa038ca24306fd01afd06be81af806bd41beb12c127427531a0453b003b2dd4e41064e8021d4d0106f9c006bcc1ab30e806f983a41bab064e3b6d94e410e906a9c1b7106fb81ab706ada936d8a810ec0a70e24c006ed04065ac00698c1b620b813e001ba806888788413c17f06ec81969081b7406dcd3944d81b6d06fa81a81af3067f01af0073306c01ab327d34e0a43d0001b74067c7b2dd0e4106bb81be806bc40066a05ebb6d8c64106406f98036dd94106bb819f706bade8419ed0c8bc1894f149806320e8b987319041820)) (cond (Nat.blt j 26) (cond (Nat.blt j 25) 0x41b711a81a300784513c1e806ee81be10a506fe82bc49c1bbf068ace9869c8e08dc1b2a00cb31504032cc441ecb31090419f606fbc70b20c006b881ae306b941ae422013506eedd98e8c6984f53841bee13f26cd96ec3b04036a59811c19fd00d8742041a220fed748041c3e0708c5fc36595201067e01b21135a65ec3b0419ef067d75faa5a81067ec19fc0019ff067faea588641067fe13658a8101fd8fa803718d41dc6e53b041a7e5393e91b0edc310907b6cc424106f99ce01be73732250c36a5ca01001aad1e17f32c7bd2c0fdd7f09f019b0066c4906cf8306d8c1b22062ec4b72c31b040070e019ab62806d801c3900037290813f1edb7539041c2a006532104e8e93194a81064800070a661f196c1064063f81c253a0001bf80fd066b81ba01a900b5313041b7a06ba818805b3062d5d9c1bf9060d01ac032e5d8169c9c1a74181aa506d952dc1bb70ab0fa06e941a75067b85e41ab106ce82b42b9e80309cc06d10a418c006fa81a640ab00281f90db41846c81be90087541041dc1c2906cc01cc2cc1d25d7042c1065b03912b4680006ecc97eb00edb8404187f7ee77a0c206f841a7a1ae62e12b0619039c6f02d91f41bfe0e906cac5f41b2d061c00 0x403f995413ed6e2003cadd314ec1070efb14c8641066fc1cab00ab94b0abc1aee52b678239849732a047f01a293ed1a7070e06a765fb0ec106b060dc19b2071c07b01bc1b6f068f800a6070b81c3b061941c7d071a1ea50f41c7f07507653d53f06b941b7b43ea97c62b048901d825c84201079108e1ed5fedfd93b09dc3072a0226646446e4f207b005f50ac8a41c7906fec0064e4388197c0728cff80071b01ae65ff547631a04a9498882730db75280662dd4a81008752206a6dd4a8118da1de50ae4add0681985c64b05a85fec03623392e610301227d22c0718c5078060ed0bc19d6810c07dc8e81a41c2f2397a1071b41c3006ab41a713bc068909afb6dd0e413370c1bad06ad81925a5db72a041ac0067d41ca2234001a2300da984041981a2d0709036a1d601233071801c2806b9c9847acca01c220d86428041a3f10ed499c99914839155836590a010da6428043f88068e061c1a32068cc1a34021e590a8187a642a041bb90fbb32c31b041a340be0ed8758043f61d601a64ec3b041a2b068b01a2d009b41aac06b9d5063ec19c1bf8065d419a8686068d489c3c868c1bf706ffc7e84fbfb18c64106f8d3a7b658c641ba9631904f0da9658041a2a135) (cond (Nat.blt j 27) 0x4032e58410dcb92804372e4e010dcb94804372e56010dcb97804372e620100dcb92040372e5010fdcb980402e5d84100c97610402e6184100b98710402ea600100ba98206e61d8241b98761906e61d8a41b98763906e61d9241eb9876907ee61da4100ba87704032ea54100dba950402ea55c10764328040372e901b98643904372a62015a00432108041d884201b98621904b8802dd8c01073801b70cb63219041af506ae939418730d76328040218c80163e0819be1405e60e2069bc19f072a5e7071c41b372ac22afcb3219041c786f36b0060cc1c796775645292a32b4421394ba75439047d09d01ce17819f2001a019e816e69ba819ec067b5c9c1a6e071c17101aad27f16a071bc1c7707a069e01c72067e4186ea97b53b06ea5cc6416a61672366ef62c06c88186d0679c19e80f8222008ec0190c4c127d072e0a26fba97549044097431806a5ed92c1071848c41c7a1706f3520071acaac1869001a700610619a165d0a815f5071a53f8aa595b0081c666ee069a58d00071adac9b9cad19ac369d4a01ec75439059d80238070a81969070c43d48c81c6aa97b54b0418600719003b1954100ec6530446e7068e01a25068a41b77068ad08a9d2d4ec1 0x40000000f04000007c1000002f0400000fc1000005f0400001bc1000007f04000023c100000af0400002fc10098763040261d941)))))

theorem ok : empty (outer blk 28 700 29 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 28 700 29 CC8.ok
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
    have v2492 : CC8.value h 2492 = h 9 11 12 := CC8.value_turn h 9 11 12
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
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
        exists_eq_left, v2492]
      cases h 9 11 12 <;> cases h 2 3 4 <;> decide
    · revert x7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 9 11 12 <;> cases h 2 3 4 <;> decide
    · revert x8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1400, v1724]
      cases h 6 11 12 <;> cases h 5 7 8 <;> decide
    · revert x9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1724]
      cases h 6 11 12 <;> decide
    · revert x10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 11 12 13 <;> decide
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
