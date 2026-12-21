import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1

-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H4.R1.H1.R1.H4: part 4 of the decision list in reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H4.R1.H1.R1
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,false)],[(1691,false)],[(2492,true)],[(564,true)],[(1724,false),(1400,false)],[(1724,false)],[(3021,false)]]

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
  (cond (Nat.blt j 20) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x798c84241dcbe63b06e5798ec174cb32a0773ae5e810dc74180400cb754804325d520175ba63a05d19b6800cb742804325d0a0174ba63a059fea63090565400cb9748041edd0a582c107b2c607c06c854963b05d5258ec100875460421d50a01281a80875b64b061ee99681075432807a9950e41001d950a01879654a0418821d0860103fa994241ea653090772ffaac1203f7262010c9732807b725da4100c85d82c10a97328065ed94e812d94c8424101d4ed82c1a8db75a042a14c601853960b040214c0c10cb98580660ed82c10254ed82c1fe65309042a54ca01da9e65b0400875328054009753105d4e582c14c8550c281a95b63b050854c2c10cb952806552d8ec10a954280400cba988042ea61601edcba6906146582c185ba64a0432e1460100c0cb975804c752960b04c087521804d39486582c17432a54a010da952807b72a4e4171975b0032a4ca010da932804b0cb972805c86582c10a8721804321c8601a87c64b06a1f592c187a964a061f2e52813fb72a5a4114d1cf4110002e5d1c1975b64b0650ed82c10a97528042a50ca01521760b07b72a52410a8521806a17192c1a85d64b043f72a2010feda880772ff9ac1da9e64b07f990c241 0x11660a4584ac286952d8ec10680e20e3b97e63b0773ae62812c4f765798ec187a954a042ce9f655281dcaeb9b043fb69e010dca878076bae6281a8cb32a0436a08601021e54c2810a9530804a0dc870805687ca54a04000532010449019fb719424106513207000ba957043da94ed82c10f60f7ed65309061e54ca81121849532a043294ca0100a96540550e5874b61b061d2d8ec12401d08401217430a0595084241543b60b079950c2410cb54280772f996c10032dc86011336c02e5c9c106297b632a06486d82c116307a00e6535041e83c372b996c10da921804372a6201a9cb32a0400874328065d2d8ec10a974280432a5d2010da974805085d82c112a0a8421805100a87440400f00aa0a3000194814100653050485d94281321650b065ed94a810765328042a5c86010c9721807d4c84241a97b65b0429438c28c3942882e98ca01ea6f53b040a87c65b06a1f596c11231241250a1021f2e568187c954a042e000875418042a1d46010c8751804021d5101087530805506582c1a8cb97a07b721da4106d00b75310432e552010ca95480436a5520100dca8005d258ca8100b9537043c64cad82c1142a4c8601da9e63b042d7f98c82410ec0ee00c86d82c1) (cond (Nat.blt j 3) 0x44e82a5d06010ab12912a077521ce58ac1973b62b042a5cc60184a973a0401d4c4010cba84806a1ed96c100a87340545d227994c4241fe65319041802a0c4201237839521a046bc3f729201edc95290693254e810365f996c14e9365ce810ae54000732120421cc86010a732180439839d90c1e47060532b60b05e5438c01fccadb98a061ea58e810ca8748040073a7c953a0500da8748043bc18212588681ed621090487725758ac117a2211acfe6210906e5f996c1d95e62b041f293654e810feda48040521b60b079948424100b5327042c29f2d4e81003c43ca1ea54e811f31f41f51a21a00002e4c8410cb32180402d4c8c1849321a04484032d4d011b50a7e65320904c417320a047b491eb2800053207041b905d4c281005210506a56d8ac1edca95906125486810a84108042c2a1318ec10e01e21e31e4171fe653290400f713f00321050419c014c814107653080429d4c201217530a04f0a10a2142d05d85e04affa994e4100a6535044cfa98c82411330761350af004dc2b402a5d08107f074ed63209043b403594d410740ed30d443721d2010dca748061f2cca81a7cb32a045f8369c86010adda7e65b046bc0122060ed65439043e829d0ca01168 (cond (Nat.blt j 4) 0x12ff0a0a4db83a04036e9481a4cb73a041f069c02dcc94100b732307b6dcca4112306e1212bc189f0b539721a04294c4201279831b60b042a60c6010025d4c601a4d753a054ed88681d75e62b043c80a9db75a06632dd6810a95318050538721a0400a97548042a5d4e012e00ac54a973a05d52d82c1547620a04afc2ac19c32e952010dca54806a32dd681edc620906a1ed8ac116b2bc0a5321804d985b62b042a614e01853c62b054e1c828100dc854065cad82c11ae3a972dca8153cb72a0436948601a4dc53a04036a15010ba60023b0622390640dc8538048dc36a14e010fa853806172dca81537621a052a87fe6b05c86d82c10b20ae1a107ed97e62b040975b61b065d6d8ac1975b63b065d6d82c1a97c65b046a09a08d4021d4d01218750a042ac2b01e002d4c94113b064a4cb53a04194037290810dca84804296a32d4a81eda8769043f8000987530661ed96c1875b61b061d6d8ec11e600b97550432e60a010cb98380432e6120100cb98004036e60011e2229821960b043fb662010b0074321804210c86010a43218041d8c86010753218061d258ec1130849653a07b718ca4100653270654ed8ac1ea6532907b594ca41edc6539065ee996811fe1fc 0x42a45ac8809f432aa2a72a5edc6529044a002bb72d4a4126800b75210425d48601849752a046d44e662d94a810049e1ced82c100753030401681697c02a61c410a87528042a1d4e0154a873a0402a1d5011a000a975404ded4dd882810bd0be37c0640650e022b0e20661c9d4db661ed8ac1987c62b04c984b4c904bcc8c3c4337f1a00f4b97e62b045bc7f068c02f61692f8a4c973a0400076210043ba572dca810ea0e100b7327043881f03e05905f4de36bb25681178ec987690471f4984b63b042dc1c82e373fae681853b60b07fae1da41daeb85a040eb9876907fae5da412f52f30cb8538042eee1798ac1dcfeb8a04000ca871049c41fea5ed8ac100ca97307b2a5da41009872304b81f984c63b06125d4e810dc985804b9001d4c9c12e62a927ea9cb75a04ce4214c86010ad0a952180432d4860100b5321040254c841edcb32906a4ed8ac130ce036a15201581da136a4e812630da9538043fb2a2010fed848065532cec1fec97690763b256810d85218043614c6010a05c28c000dba80040372a081a84b63b041a4c982a15060107b541760b041f4596125c86810036a612010fa98480437261201eda976906a5ff9ac1a9fed7a044983fb69601))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x7b7298241fea643904df7fa9cc24187ca64a065f2992813ee2fa376085432804bf9d5298ec108542180767a9d681549732a043654ca0133a3ba000150c8813ae3240703ada7b653a04e9c63a83e63a63e83a50ba654804c94e84c90bf4000dcba5040372e9c12ea3e200ba9770534270da8758040372a18134e8cc86582c165a0cb9328064c6d82c1641b033b213b3a3121a9b653a04700e8c1e54c5d82c10e1973b60b044ccdf40254c0c10fca93b60b0436a4c601004cc2e43e43d800661ab1ac1ad1ae1ee0671b00681b21bb2670c5d0bc45dc6f5427a1bf17ba8cb72a045b418c007112e00cb754043d4de43c82d400ea369cad86c1169217630a043729ca0100cb72207b718c24111d1a21a31a41e57869c3d83d45c47d85d0bcc1b05a0031d494106900cb75604036b2400c840c10cb732804a2dcc6d82c12d12af37a30dacd38f1774068802a400b872706086d82c10a982180512fc364321860b0401cc844100b7326042a1cca010a9832806a1ed92c12a51cdc001d50c0136000654350662d94e81a8b654a045a42a10ca01173013007531307b6dcc24133a004c4abcd9c5e8ce0cdc0004321204150c86011661671681691a90054307045aa9d2d8ec1 0x11390b900edca5041f44b44b89cc9d09d4ad89e0e9fb7290e412a264032ea5410b9a73b62b0444b813a0c87528045f81f0f983901f8ed4e3a506f4b03394be0a9653804afd1a0014e8c9fccdca84032a100116d16e4622b34602b50ca853807aea1da4128000a98760402a5d8c1edca97907aea5da4116d2370740ca98480432a6160184ca73a044f50d88802164328181808946a800feba880773faea81a85b62b05e48ed5f00c8c7e9b00dc842047f0b985e05f0b9363ae56813b546001188032ea4010ba98480518402ea5c8146100ca982048f10a8ff04e459c98c2ac49401d4c94147d66132dce810c8421804e1296a12e98a8185ba62a05d4e98ac10cb841804036e10810c85218045b4adc5a4ed8ea75a0656e98a813a2ea721090432e54e012654e9cac13efd8ea95a0430053edfea976904bdcea98a0460dc8418045ac03ea0fdc84804facde0d940321d50197ba62a043214c601146fc073ba62a07fa988241ea6210904f85ced886813e10c9731804f8803e307a07b0a40c8732804014c404100a87630479b72a1da41edca76904036a600100ca98004329cca011ee40cc4fb40194c0c13bf0b536637aa73b60b05e54ed8fd4edcfdced54ee982813b3) (cond (Nat.blt j 8) 0x551d88681567a5cb73a06972e4e812f536626ab93e62b04ae0f890e0da4ae4cd400ad1fe1fc1fd1fb1ff46b44da0991588b8c9949988dc99cee08e5626826a2b71432250a8530805d4e502a16d8ec12800a9854805395521c86811e90a54108042a610601004310005060c8281263983b62b0498c047f853962b06616d8ec122c2e1415320a048b4dc002312b60da98580436a506014791fa60a009853306172dce814e2732b60b048cd0e8a89525c86810d85418042150420185da93a05064c82811f1007a83614c201753b62b0479c990ea50c87c80254c8c1954c63b047cc7b07d07b87c40062581b41baa5ed8ec106e22006f1bba97b64b04a903840261ccc106e06f07c00da9820425d0ca010ca752804329d52012ac16a4f50ca742804f9044787459cab518c1ac69c7901b06b8dc8372152010a985ca73a047c81b89b4012d2ec4720bb859732a051c82f01f11c0865cc28185ca74a041a0ed438438ea6d8ca81754b63b0438fd8c842413fdeb7f63b04cab67add6810d952180400ca9758052fcda02a58ca0117e4732e400ca8620432a1d60100a8761049b0b882a40329d5010ca5308054ea58a8108ae9190ff0cf002a64621311a742d85a973a046b40 (cond (Nat.blt j 9) 0x14a20ed4f74f600accad0c07e218530a04bf07e03b14a55c94c856402e609414f347a4f447f98cb32a043ea486012b82bb2671c880500d98da0936a4a400ed97706a32dd281a8d754a05d2d8ca81d75e63b053ac0142801d4aa8d802a150a01849732a055991f002f40740a053800854310472ae23c2b10a9842804ac9086182c14232006cb916908b0dbd1cc2ed6989c06bd1d8b07000a9852054cc372a160123d607a5521cca81218730a04255086010a54218047854f4ff262d8ca810feb95804aa12ec2d02d4a992f36a3adec1423424013ac5c551d8ca81ed63219052dc2c12e0fdf6df98ec195cb32a04378af54895f55f92c482bc24ba551d4d42bc3725520122b001a4fd03fae62010a30ac85cb32a055daa1758ec15794acdaeb75a0552a4ca812e22b5a5cb32a04032a36a0973218048de61ed8ec10734fb0da975804aa8cc92ec28551cc86812690684cac0e989995c12895c55c928d2952900007632004cc53b48c0ca06f0c88250c8601322568005430306a52d8ec12ca907b002a5cd0132f2a507a3ef47d2ed2a92aa2c53d3cc7f87b47e120cb809c4ad09c072b62ec2ad371326daeb95a04043e38ac4f418720a0404b027b4d423123f1ec2a92f6 0x1859631a041953d57dd7d8887a990c2415b05ea5b11bd5b385c974a054b13f13a805b01605b10cb8528056b97c96b47f4000dba95048b29d6d8ec11304f30dca7580438499801d4c8c100b9737041a55f87ec2950ca010543208049e400c8404153c56106d262342843ed6cc2882e661ed92c12691e74ef5334f0296a5694ca5698cb0ba803729481a5dc84a06972dd2817c4edcb309054f802dcc0c153c07e0a1260001aa132cca8123e076218430a04abc022407a23c07d5385390674a12e14a200edc9504e9063221c0985b64b04ea4eb4eb8ebd30ad5f63e15f81cc817fa976e52812f2597e4a859432a041f54cd7cce534473d97e63b051ce9765d2810dc8758052fd1a12f92b57a57980081bd7d0552f53046f4784774790216a5d2814bc00b9743051a84859632a0616a4ca8152a5260034af4e74a6ed6430905794007152700d64350403990d415265e2da7e64b050f52850f801370ec0ed2a50f70f04f50dc852806172dd281743b60b055f1794aeea16d92c12bd5e82e785da94a052a01f050001d50c4107937c4ab0714fb1e21fa1fc68394a8039c3a5cca01560554b475e42e3192948650c281219530a041dd5d836a50a014ee421960b046c46bc0)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x613724e8184a953a04ed018df00025d48c175cb92a0504fd5a10cba7480432e9ce0174a953a054c6582c1539621a0421cc42014bf73a921a04ada9e62b04a3a63a9000372a40100ca97405d32a4e813a21bd5f33a5749621a04f4b8199e5d72a4a81a75b62b06ea798ac1d8eba7a040675319d8e0002ea59c100cba640589dc4f45ee5f284ba63a065d298ec15fb0d875380432dd020122f749620a04ddc98763aa5e8175ba62a059a99afd94842410ba952807aa7d96c10032e5ce01edb97690509878169cfec1bd8ec7ed8f47f830805be5bf5e05fc397e97e401ae754c63b04aa432d4c20100b85370495f55f60fdc758057dfb71cca4184c973a048ad6880321cd8122b0c83218043215060183ba62a044c08b80fea63290616e98e8154ba63a04cd032d5020153ba62a04eac89c037547e00cb7340405ea2a14ad0ba73280512380a7531388e87482e98c6010ba6308055896a57908e8018c84415a51780cb75280578d5c88808d59857847bc5e97808dfa9fd8ec103b7298e4100ea635052afa8c842410e25a05a157f75ba32a056f58916ed4858c2c15b90ca652805294052857f5a1421630b056e42e990a015b62255b501690797ba63a07a98c42414a1 0x1063001916a50c4325486010c8741804c359d19cd6a8beddb01e5da9698057272e0e55734e9720db9e65b0588ae1f996c184cb53a0539c27356d9c0180af90d40643721ce015bd0763fc53253e0ca8738054ae1ea54a812b6077015a1d88a8938d8fe9321ce810a87418058fd3ed4bd4bb727996c1595a0000dcb9704037261010fdc9780403725d0100db97405699ce8371d52010a96f400ba62305bc65ce98ac13ff4e1d6d8ac16340075320055cd3bd7b4653c254e9cd2936dce81538a8db97a042a1cc6012eb739521a054c94d0006787cb52a041a0361c86013fb1800a75218055f456b95653f6749521a04fe0361d0601d87e65b0400683eb0620da7418053b01c53b54a1492e5798ac15a4002a1d52010d87548058918aaa3725e8172125d4e58ac13e175cb93a047b5d0874108056f01a54806f36bae5e81d8eb97a04369d52013e90eb3e668185d2a48681017fc21d4c6016a86a45b134a00edca3040372a5c1332b725e8100feca506132a4e811f90fec84804ec8eb97a05ad1ad41b1a9dadfae7d96c110990047119584b5606b24f76b3a7cb52a0461d4f0824cf4ef2ea7996c17004c0372a54146d84a753a0466ad4f26ae06593cb52a040254c941) (cond (Nat.blt j 13) 0x4025cc8c1739652a05cbdea402e61d4100cb97006632e5e817b1009874705d2594e8172d5727215740a66c384321d52010e16e43a16ea6eb2ea6f07e21ddf1df84ccdd0032e100136013537837a006521305ce58868112a45e8848c389ba83f069cab55e96b40194c4c10c953180402fe4a545ef450a977f5fb5e47a013767507e53b7720f507633c3334aa0e10ed0ccc03c0c9612a54a815a1019f14f0032a54c10f4003d57c8700dca96054e4447a2a585cb93a042e402e4c9c11206735b72730fb0b90bc0bb0f412200ac17cc2f43ad8983c003729d8107c00dccae1d6a58a810fe7a485ca93a042f9af11ccc9d525886812ab47d5b10b80feb75e62b043a9e077dcfeb7a04033e7ab0ba00ca84205dfa12a58e81001d41d9599595be1d95d8d1c81a018031d4860107e00a765405b5e15756418dd00c8742041997f83c4f5730fdc74804d9b71f996c1c7da95a057888495a9a83b6ea5a41775da9fe6b043f6ea2016ac00fda840477360fd8738061f6e56810085770fca748055d32bf6e281db9fe6b0407795b757a987e65b05007342ea7cb95a04400a8742055c178f72ba62c1021ea59681539feba9690773aea281019e19b94aa13254e8132076f5ad (cond (Nat.blt j 14) 0x7b6e61a4137f06f00c8c32e152010734746332eb0c73218058cc01cc8501879653a04ba661f18ec15f45e75e95eb6849978d7c0031d4d0100a7534057d57d0c91e9dfd1fc8bb4277f1b85bd01bf4f7b12484fb625182cc2d19d837ee5f2edb952905d885dd8cd8b9a9000e0c7db95a0403729d010bb0b8558b42d02c800ad74c953a05cc17b006e07e466a103913e406376385ae6e80ac74cb53a042a800c9321805800c9534044b83b03b5ccd8fc182a3247fe0ca9418040060a99a1b882cc388467621ca18816a17918c4266312012c0ea726060a43f9edd3c8be8c8801802a54d0103723996c14bca7c853a042c82c17fd9c82c4087cb53a05c856856f58a83dd4dd3998a14c989d891898057e4787b24691f3005321005f8d07ba7b43dd9df85da83f9f0ff722728a87b63b057e5ca21f2e4e814f37fe2dffc84e772f00b9325061f6a4e8140ba9ae97f83fc0398c9412b9161da7e63b0403aea5411200ff0eba748045940759321a05d24c86810f86f62e301fcc1a5f9d2f5c81524c8681005c95ac78007ad87ba63a058e00298c94117d3a876876976b0dcd8325d060156762372d2e52a901acc4e1eb83c1cdcaedbbc05ad17f16a5ae009732505cca582c1 0x10e11e02aa48406b0018ba3daec361cca014f77e01a7062e03541a5fac2fcd72906272842c0feba7804aa0a9c0061fce0cba758045dcae97b05cc0329c860176e9f98ac142600ca0a88afdc850ddc886d5b72172e528147d7fa7ee17912312400187252b3f3060f818737b77b806090186574a952a05ef1ef47b418ae7e527e7e70da7528046c407e71b117541fd8b991e40b87e63b045061cdd6a4ca816a127a6f96fa0818766f86f67215604c017700a87330418a70ae0002a60d8100a9736055183728c60100ca73104032a0c412b723d8ec11696ed7ea6ef46d061b45d05bc30628047b32ba00efcfcdec896f77ba6ec1686ee7e917346cd87e63b04ae03fb6160100e759632a05ec8eadecf6e798ec175cb32a047fded371f98ec1eb9f63b06e5398ec1180321ccc16e20b47bf269a5cb94a043f72960166c66b66e0ca9318041d03123010b92c1de9de508c39839eea798ec15673e30018324eb3b3060cddddde01834061b83901836007b97a08f0eb407ee321530b0794c842410a9db9e53b05ec4ea404b54b65fb5fc2fc5fd0b43218057f57ffb72d0e416200cb874805eefb6e1da411c021d5001008754705eb1eb401d50d41007542705ff1fa41822))) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x419260609418b0062d1de018bd062f9ddc18bb776061eddd1d2a4ca81010e86060cc18f7063c818f1061e41823060b018bb5fa0649018ae061d818b91c18bc062c8000a9634041f802a6198125f8c1fc032a4cc10a0101837879632a04182e063b418ec061d1ff81827360062d97d4cfc18ff062a41871062d3f9950e41062d818ac0018350a4dc9e63b0772398ec176876a063a07bc7aa1f725681063e8df4182d06380ce818ae33b14186f03b72a1a41062fdbcc32a50a016be338061b1d254ca810609418aa060b61f2a56810a67621a60018b0061b4186373a009cd9e000a67e606288f062b11b018ad00ba9820402ea4c81edcba390418abedcba79053991ad9f59fc26682a3009b01834062b8e3c187f1418243fdea63219041cc3f4182c20984754182a061941836ea9f63b052e0992176e528106e001bdfe021d48201087420804182d003dc182694ba63a0528818237ee060bcc4b258042600ba937068c6d82c1075062b498418290628c3f002ea5cc1062b4025d0c41061c5d0e582c1374061cd1062e4195fd8fbc018c84c12f17f6974e63b0419019450622635230c8432805fddea3723992c10650667e31aa0fdc8580418b9062e8b1d29d1f81824 0x153630193f00ca870041cdff818a84a10a6060c03e05e1da8036a1c010ca8548053181939064e0036ea5c106585fa836ea1e0185a963a043daea3996c1212fc59d20019310c19240cba878043e818fd42b061d461c19201654e13c3cd2f4006490bdc8146061cc5909393d018e107e01cb87d8193a0f63c187e47707c06098187f3e906080182775e2419210648c18b62f60cb871804036e1c010c85328043614ca01879531a04613e95ba63a047061b018ba954a63b041d93b004a10f04b21f00e94673e61003721c81064b03fb61e017ea063c418690648818f4064852d58bc07e21dec80062d43f721e011fc060e006c32e1ca010649818a587ca94a0418f3063c61f2e96813eb4647ac0ca921805eecdcdfd5fb000ef7f90f00636bb6bd576062063fcacc187b064801d45c818b50a753280431d4ca011c606c0629c2a1d0a01004210104dc418381bf0cb942804192e941b60b0419211253e3063a018ea061f4187b0629818a000183c06191fb018651aa0619c6a40064b59063981a8f841aca063d818f524eb418637787eb06191f946d832d4ca01531b60b0421b7063f5c946e400c7a86d418f6749531a05dd9ddc6cddd418617a0021ea4ca810608c18f4) (cond (Nat.blt j 18) 0x5edd3d97fc19af066c45b418f116f249bcac8f98182d0050638002a1d481066a5d650c6813ac060aa9f2e52813e2165060c80066a019a94419b93e13ed060a0182a2ad060a761f992c13a913c00dc852050f82063a84bc197f065e8196a013065f11ac197a759432a04197800f842d83065b859c3d2a56d92c1065f81974065fc4e419a10ec065d819a506598f8c19aa065ec19ac065cc0065ba1ee9928137737b065c81964137065d00875963b061d6592c107c063f818f70608818ff171987d65b05cf8432d00b987105cc4036e6101001975065d995a2061b019643ec5419ab0ad0618cf062c818a700dca840419a94b10818e00ab065dc9f418a8141960060fc1823064dc186a18f9d0f8000ec6330418bf42e2f2a798ec1062e41867141833065d09ea1f2d528187da94a04183aa94c63b04f8407fba95c63b04036a55810659a1f6a56810658c18dba99c50ab63b29681001967078064ac196b7f7061ed9b00065a5fe81f81829062cd2b1fd418b41237fc7fd181932a7db95a06a32e5681064f9fdc2a14ca01065d5fe2e1798ec13ff1224a062f00192e062c1fc9fd9fd00063c019750fdca7804187122006588192c0608a9f255281edc95390404b2533 (cond (Nat.blt j 19) 0x1ea642190419b407431080508a16590a81066cdca58c68108521080419b30688949d8c6817b00c975280405765350a22b30ca9728055a019f82b4110ed7c15dce5e207f4661aa062a94e63b0771f992c1066001a2287cba4a043e418d3900250c80107a729431a0419f6166a43b61b06a4ed86c10ca4328054a4c4281dcae64b07990c4241015a80321c8811ab071312e81a262ad12f0fdc72805834008721080429c842010c7210804021cc9010087524061e50ca810ff00c732404029d484113022c066dc19b54b027f98c8641067ec1974edc94390450a50d8e819ea309e019ec349e8f2a137fc7db94a040714bc3f29d6017ef27d27e01ca7c942a048005aa61f98ec1d94e63b045e860d65ec3e2605f05061c297650a816f20019be87a942a0419a50ad86c13f5066fc027952462d066f419bf0b675ca94a04fccdc5a889f09ec01a20648019685e75ff060ad8817a17a42dc0261d141064f4f8261f192c1874960b05df803195141006543705dc0196d33c060e8196677500a76440550cb8758041973064b818e817f3ff009854104f463063e4fd0fd699398ec1063e45a372f992c14032d0ca01065ed0c6d82c1065e05c43f8c066a4197f066a824fe 0x100ba945041a72069d01a3143ba61a07fa994641fea6109042e994e01532610b0400098743043a52a03a83ae1d258ac10619c19fb066d4183b068e0183f0074320041d0842010648c31d0ca01067d83b0183e0ea6a1068f42ae1ca586c106f069996b43e81a0d6ed069ede8432ea160106aa848c1aab06ab12cc1a7d0bf07e6a9147901aa306a841a76074081aa407f2c3b01aad0ed069d41a710ee0a10a3014fde4ea0716a90634bd235066f52f8ac9caa4c6811fd0eba728051e00180190c801fe6421904353a6616a50a81701b80069f03bc1aa5532012bc8a01b14c5a5bf990c641069e81aa301afdbf0395bfd9ec3ea1d60100a8724061ced86c146e00fa984042a0842010e2829631a042b8a0668c8181a713949d0c2810603bb58c4241441a79067c86ff25358ec185c942a040069b91e8628b381bea7f99281012982d02d424781080b6240187f4288a063c4c7740a3011e418e90e0a50c6811c7ec0843961b0650ed86c11b24721b30a852080419949cc4281011527431a07f98c42410a52108041a68a5c872a047d006261d5f41bc2a1c82012f116d00742000661f992c10a8642807f990824101a801a30301a320019fa0ae627ea643190402990d41))))) (cond (Nat.blt j 30) (cond (Nat.blt j 25) (cond (Nat.blt j 22) (cond (Nat.blt j 21) 0x4df4191fd01a2772e67006ab480063103043e7b718424100feb65041b3f0feb94805bbc5c610b186c10fa9428056b8183b07d0688819c006d428631a0662d952815ab001b300c94328043650ca010943208040250c8810094324049cc025d0cc100a98440402a61181094210804025cc98100c97440402a5d1010097520041aa60670943108051721067ac1ae306da9b654a05c1846eb2dbd58dc1a742799508641a8cb54a0419bf00a069fc2d81b260ab12c0bea8b632a0577f9069c01b246330608c606ba85c80536d64e63b0419e1066eea72d5281542b61b041a6c62f6ed095432806617192c1985d64b045ac37260a01062b41ae20add95e64b05fe82841afba8d952a0406ba06bd00372a1c15fd67506b85ae81a72062a4706ac802ea5d416656f74e776666b06a9d7fbd94c8641742b61b07adfd96c1d9eb74a04006ab81a6b6bb75ba64a041a3d18018c4141427631a055098c6c1068c1b91d2d94e81064cc00063101041a2c5d09d94681742a61b0402994541d9ea74a05af7a9fd96c1f654219040437651a05d0ed86c100cb74204032dd10198cb74a0402dd51c1a9cb74a043fc1a370b5432804197e0054313059f1d4ed86c100ca746041a690b00ae 0x41b6a0875108050a1d4681532b61b06546d82c10dc842804406ed892837290a01064d50aa54681066e41b61001b2c0fdc828050b41bb006cb4ce97eea325ca817f613653882c731a05cc6582c1001baefe65109041a65db7e65b0419ae46594cb53a04192a7f00da432806a36dd28106ea36bae5281daeb74a076b9952811b90e10dc9428042c41832001a7b0ad6a3060f81aff0a819d46d82c121d8019e600b753505ee10a5cc681829731a056fc494187e0c1b7f0055d6f8490187da8d942a041b7d01af1cf5a844069d0298187ba75b61b056ed0a5d4681001b712059c506985d98edcb6a8068e1a801ae5068c9fa0606a941b2d4ad1f73ae9e8126f0dc742804da8058a12f641b7706bc01af2162069b8973767b14592172a5281068f5d88ecc76a467c06b85f9150a586c12be06a801b284a8729531a04193c001b65067b9addd6a58e8174a963a041b2067706691d0a586c1065c81ab6001a30240429631a044d5cad8c68175b631a041f16a81b3506ab01a30edb7439041aac068c01ae506984186806e829751a041b680eea8db72a04006b801b656f806b881a6e00cb842041820068ae10ad86c1068aea325d2810750fa8428043ec18b60018ef) (cond (Nat.blt j 23) 0x430708c19a307330280d070b2a3194e81070a4006c841928060c02c01bef06fcc60a8108001ae1201b200649c36a60a0106fb42a81bbba95b61b04294254c420116c06ed4182c06f084320806a72d4e81329510a041bec001bf906ba8197b065e41baf06ec41a4ca1d468106906a06b0da8328041ac1b6a32d4e8106b06ff41c8006cfccdc021d088113013b63400432000419c1aba054310804210c420106ac9ca12cc1b65067c1094c428106ea04fc00032100042849c01ec1ab81c19a40f9985c63b05f89c901b610f60d9a2632d52810bd06ab43b80710a14c681071005310304000dc9800428c19a00b01ff0b106d06f9d206ad50b7b65d0e410a006ee41af606ab41b3006bf01bed06a9edd398ec106fb4600dc976041d8371d4a0130ef9fa8b881e41b7f0dd72e528106cd81dc606bd41af7064a01b2306bf484ee33e007f4dd18a53b41afc2458418382c02ed4aa2e90c1b346f77b533900b943504dc9f993ac4fc7241836001cd50a986c106bc019230cce53a41afe0733b5f653109041b93d50e0000ca751041a3443f0da7428041ac183074cb93a0432e9ca017be137001b2506a941aa7972b61b0402e5d5c1064d819340e80f3007542005d0b186c1 (cond (Nat.blt j 24) 0x4000543240449060c6f81802801cc28c2a508201070a819742aa06e8db065d47071d80064d0187c6e8065cc1a7b0be067d802dd44c10f3edcb51905b0018b807a2261b8009431304d8ea36e52811b7266068071c0006d9c4081b35067a41b36067b05ed6cd306fb8185c8418b52766b9071c01c6e001bb506dd844ac120071b41d4ea01c6f77d27506ee80194c8c107606ff46d00060b45d5dc4506ecd2a5d0e586c13ad0fd441cce942dc584cb93a053841c01b7b070f4dd01c33429310a048fc006cb819e006cc02c41c3b0f70da8428052f8190000ed633041a43dc5c45f02ac5f41bacedc65190568c2a02a7b6e9da4113a1018247686330e9067802b169c2be9ced86c17b37c1a90e5d468106ce43c08bc006c894069981c6000dba420419e0064d01935a87d63b05aa168818a4973b61b04f06cd418f806ee4806bf01af609ac0193b0a6142f00842961b0418fa0a842080468418c00679c19480853108045fc1be80a298cb53a0419b7061dc52003292d94e81a8b653a0419ec3260a432080419fe067802ea616d86c1983b61b042c01871328510a0400709c1bae0669dccad86c10777ad07a0019b17ef066f88f4606bb001d94c01060b252d94e812fd 0x54072ac1cb354aa5784ca92a041871060d81ce0066b49e18badd798ec156e46f53275ca93a043cc03849818663c40729c1c2318a953e8329cc601647981b74575061b41832072f019a92745e05ec060bee9f98ec15ee5f95fb001b7f06e841cac06cd5ff81abc5c05c1bb01418797bd101c68068d4a1225fc06188b081b7e06e801cab06cd1ff41abb58063606ff8d4f5061ed573a961a041d41b6f072a55c01c7b060b57a819a4625007f036a516507e071a57d01ca84285262ad2ab0018ad147ec1a2e0097533041f01bbb0719d3f81a35932b61b053e212a4ca812a92a7001c60068b54ca586c10f95f3060e654ad82c12c1ab4068c880cb9718058b01bf406ed4025c8441732961b053a41a2da92b61b0484f084a732a056f41c3706884da92a057dc1976003ac19ff06b84a972a0429c1c25068a02a01e6a32dce81001981a2507006893994c864106cf00071e89b818f7dba9769041bfd065f4197e068b8197f0668019a176e06a9c1a818c19a41e806d832b61b041c30069a818e00ea06ce41a800a9076310807b718c64160f070f81c752690097522057f0187677c06fe025cc420168206fac1be72847bb060f018a2060fc193c01ea402dd51410a01b8))) (cond (Nat.blt j 27) (cond (Nat.blt j 26) 0x5d658c281ea97509065d698ec1071bd2002071a41aa3390f81cf442b2f2328001cb8070b8321d4e010053213041c2f752b61b047bc50638c3532631b042886009c03e41abb10fd55429651a05200290307f26e53f06ae41c68129069e48fc5a7a99442410003a994c1a97e65b041abc141c64119c80070f3aa5d4e41fea6319043faa6201002ea5d2010ba9728054d0afc242b6be0aa070941f41ca6430071888f43fc0070e41c35070dc1ca51a706713f073220142ea54e0106eb466685ae061e418a6067881c6d66d6710018356657a800ba613041d0994210842010a42108040210c90100a43240573818e706ec0906f988062072e59b41c3506fd818cadc191d2594a8106fec1a6f073b01901ced06584a752a041ced2a52c1c244f306e954e84883071f29d72cec15ed69b36606ff84064066e40704d18941af55a4ca9e65b0763b29e81060fc19b6004ac1a61068fc1881c770e806ab41a6913106406bb41a6b0e90b40ea06506e800072f8ac8193b0718819e20678c19e40679419e7067981aec0a8a4d752a0419e8a4b632a0692d94a810642eafe6520904192272f06dec1c720ac12c017ac18a27e6081cb9064d8197d060c0006ee05071c01a3a6b0170 0x6975d0a810160087522042a614a017b726b0af01bc9bce61ee9ac1072fc18f9063e8197706cb52d1d9dd6d8ca81849632a048d0da418e10ad224073e41ca62af46f4a7073dc1cbe94b631a04a901cf50d9410804196406f84aac19710975418055058c2c1001b0325d4e010975308041aa4097532804021d4c816ea06e00b9750041cef0053211041ab6071ee54ad86c1852961b041b1e98025d49810975208048e025c8420107b0749c18e7063a01d29063a81a2c067881ce716a07d075b81ce6064d9cc8ba4eb8ebc217517d1ec06b1f4064c90fc1cb24a900aa8ad8adcae0ae4ae800098757041c620749018e406397b72e96410749418e66da875961b061d658ac13b9075210805006bf54841cb500ea65507a9948641849652a061e594a810723611c1d4c4201ea65319041c3427457e06be3a94c8641072841ca613c97ba53a049d5f2a9327510a041cb6072e01cb7072e40141c22081b7f270063e81c7e749cc0468a653109041cb4427531a041cb5071f000748c1c7f3216ad720001bfc060ec01d0c901072a802a5d1412a80728832e1c2013fd879610a04cdd0d51a11bd09650a986c1ea94219049f5900db93b09fc806fd400cb75080432dd4e01) (cond (Nat.blt j 28) 0x4cc4400a9854041960063801da80778c1aab06bbd3075b01af2541ab07e85ccc9fa818637e4428731a05b06898006c8856b3073dd9fc1d6a00ca873040321d18106a9d4c4193b06b8d00ca8428040301cac0ca9838041938066a8d0648c8d432950a012111019ff0819b57ff7fe52f4327ed064f15b0187d069f134f23fc001c3d4f73ae9681340007321506165cc681063b8372146013ac063bd3066bc1d78070e01c6c0002610c41064fc1875067dd3a89840069ec1a7a06a84c8c1d3b075dc1abd95cb74a0610a5c6c100dc9540437254a012270dc5428042064e46b419f106394b3a40019ff0d84328041822073981aa5076e003fb2d4106ad81a6b7f73eb238d8eb94a0419ed53a54cb73a053b019a2001cf6326073dc18bb26c00b7435041d2f065d0036dd481067a41c740fed758041a731018bc06b94decad81d2b529731a04dec8c81db1075d8da4cd81aaf301db0a8d742a04038187e1d4a1cc68106ab01aad36706abca06ac49a5b632a04ecc06402e1d40100b7533048a41cb917c0f8281d650758c1a63062a5d062ad3c81966072c8730294dccd8c18b4061b418790fa985805596152d8ac106a981aa806a9c4bc1508420106aa0eb4acb5d398ec1 (cond (Nat.blt j 29) 0x1076b02d818a206f8c1e33060e10e40075bc1a3c06d9418b1527566067fc3077ad5f4197f06bac19310e51b76c1a3e1f0073cc19a0067c81cbf064e951fa6a54ed86c1001deb39efde8c7e1f80bad4ee98681547610a0419bf379076980431760b04285f941d69068d8b77d77e066981de61c1d3418fc1f8c1d6f361082984ec6d4a13d072e53a5dfd3acb9c19b0074d819bd06be53b01da4066dc19b901a1f00738887ba77e067dc1cc1de8061841de900db852055c21650c6815ac0768559019b63744fad8ea94a043d8053b7ee060ccfc4fc000c87428059fd9066dd5a5384307f3361ea7ec0cb842805ddc00628845375e57b1001dbd130076eda80196f067ec1abb06486a5ed86c1069bdfc02d01922068b41b4f07b1301311321333a15258ac106ccc907384196e00ca98404193e066fc186e072b12c01afd84ca72a05cca986c11ef076c01d29954b62b0446acc8db95a06a16dcec14b60019aa06480196f065b0192106b981aac4b6065c0006acc032a5d4106ac41ab806abc1d720768c1cff06bd018fe061987a41afb063a6572dce81065d03fb292014b2065ac1ae406b881ae50018b70658c18e3061ac1de606bc87981bf906be01b7401509d86c12fd 0x44989c94c9d86c10711ff2203c19600ad067b0196c078918e41e6f06cdc1b7b064a81df8072881b7e06cf018743818ef082b02a86b46bc00f6078ccce2972e128195db84a04186d0a54208043fb65601543761b050a184281428310a07b661da410a4310804cd260f186c1a4d983a0403b106cb4eb89dc0614076e87d41a7906e881d262c18e1241ab45b30b727600c874404eb150ed86c1075d4eb418b6068e49f81d7a4ae0628c1bfd079b018a25b34b60dc8508041b6a061c17be16584281ed9431904036a51812e043dd8eba4a0419b5078841e2307780ec4ecc018fe41d6f26d067e41daf0c8542804022a008542204026151410018b42ad009843304fcc7dc99c6bc1da908542080418ae06df81d6d078fc1b3e078a43076ec1db9081df9063d10d4187f1f7001dfa076ddfb8594007681f9509cc4281220007941add005421304cec1d78075e59e5ce43ac2c8e846136076d81d63008752607b72d4e4137e062ad60eb06580c890dc9949805981db2077c81df4076c5eb04fc00b21671681e1645a45a83075d42075801ac19ea4e94f4063e566e8077cc19a5077c40064f8600ad4df1d52d8ac12271fd0d97548041d72064808fc1daf06f80036e6081)))) (cond (Nat.blt j 35) (cond (Nat.blt j 32) (cond (Nat.blt j 31) 0x107a98ddc54ac2ec004310204ef01c7b078b41e35074e01e2e066ed9fd6d03841e30078cc1dec077841de353607a801ee4954b61b0468c1e7d0095422041e7a065dc19225ec079c01cfd072b01ee107b8c0277076982534078c41d89075e41d7a013f90bd9f00060fd4d01a3b062b99ec5078bc1aac2e653247242e06c941da407694ff8ed418ea064a41eb80dba85804193547200ba847072b6e52814b14b3001e2407d00854240419294a40cb881bf9950c641075c41d72011ad1fc1d7e075fcbf81f46d09f01bf7071f03b8006fec197b0098755045b4192c0e7068981e3e532861b04021d50814f2079d41e6106d9e61ed86c106cd41961062a99bc1d2f4b27f7075e0192a2f7277075e41e323a92a607ab04842fe532dce8122e063f01c7d06be0020c84412a106cfa60ad86c106bc08c6536e0e810fed94805c344a41e661c1e2a0c3e81e650f5dceb95a04006284acc84602773ae528143c971a043710ca01003b4c943bd2f1532e0e81061ec187c2aea5d984a04ca1c428106e9e5c6d82c12fe43a971a04bec00b254a972a046c81bbfa4d982a04193c072981baa0da5328041c019360019e9067a802a5d9411330708c1e3e4bb7fd6393ec075881d63 0x1071801a64071916e01cff0018a4079b01ee673f7610098737049e9d5258ac1832961b041e60448d0ba069a1250ca81072e52d11d18d93a11c81d686bc6bd081ebb07af41e61079c018771fb22d078a800698877fe73f7ff0875408041abe0789c1e285b10689c1e2d07bfc54e90952108040214c981069c81d377680738c9b09b53cd524c4281078a01e2907b8c1e2f07bed48c1efd006b07dc38d8d08a53e8056c1ba853961b04707889dd01ab6873961b0429cc42010c7310805afdaf8277207bdc3073801ba67a06f101dc89cc1cbf0768db84398007bd41bab072f9eb40075801df20e45fe33d271076b1eb5bc81a6a63c06f85fb000f022237f3f33a4077f4806ce18dc4ecbe802a1510100c854404a981db50799113ea42c076a5bb0fac032d510156b5b5531075d03721ca015b11bc4f25b24a21397ff0c1ea8081a61069881cb5075b005a3060856941d67001ea8079950d90e00edb8439041ca20ab47d4b107285a94021d09815b90e66230d874280539c1df0077c4bc43f81df63341a90b973f07ba09fc1823237081ea207a907c41e3700197c081e75072c41ee807b99cf01eba4bd5f127f00192607ac09f92f00078e058028948419380e31c1e2c) (cond (Nat.blt j 33) 0x56dc02ea5c0106af5bf4032e9d41064bcd073981ce71f95b200b8751041ce9073ac1ced1ff784c03271325077b41cf74f24b23a92bd5260ee974b62b041df707584a98aec1e27075901eec076f4187936007380d84026d43e0d2b41eb1073d002e5d141436523077d41d3f4f05b8076d15801bc0078801e21078901e23431078881f34467472101e64076cc3bc1d3e06fbda8032108201434073c93b43fc2a5952010660e82fd07cb01bbe00e90406df8cd4d801e240668801d0c4c17e607994bec1f2a07cdc1eb607cd8ca87ec1f3800b753704e84eacea81ee43a33a4001ced06ad0ca01eb42f9061e43e81d2d2e02fc569075cc18702e607cd01f3507cd81ee3073fc04a3077e41dfa077f41dfc42a07cb422641640fb079c81832773060cc1af3078f5a068f00265984b62b046d819b3281e3b068e861e168021d4d81061d4bd41c6b073d41c6ea53b61b042079b8182e060bc1aef5806ee068f82d01dbd5b7076f84801c6ecadb95a041cb00018362f60729c1a20778071943e4c809f01eac2f1061c4707494021500810a854080437210201071a419b27a007ca41f2a27a07cac1e3d5310088dda01abc0ae0c854080579551cc42813d02eb070c69721ce81 (cond (Nat.blt j 34) 0x58cc1d7c070d436ea12017f663506ba41b3506bd01b3306cc81ea900806a9c700b973504bb42072f41eac074801f7d07df8bb81f7f07ac569400730719c73e10d4d81f7e07bdc1b2f07be61325ca810019a1077ca9365ca81077e41da0001ef8074f4db01cfb069b01cb807bf8007a841df006cac1c2c635071547210a053b29321ca810758c1f77070b55f57fc0067a1ec9246606bc01ae407488de81ebc07db81ab7736070a01bf70688c1964077c55d01cf73b93c187e0053215041cee06fd01cac07c84a1ef13207cb10c52806983f10c2172e128106ea801cc40c10fc0e10ef12042a971a04ef81c763e9140372618108196407c9c6f03906dc0a5db84a041968071c1bf0306ff01bfe01ad01cb41b41b9065841966071bcf9f6bae12815a006ff0fa41bfa003ac5ec4e01ca927c0042102041ca927d068c17c81a37068ba152d86c106784cf01a25175071b83694c601074d41ce9075b81bf906fcc1bf806fd01bf607198006da54c6182c123a071fc1be33742a027727900ba0ba42bc284bbc59dca047a200a9842041ab3073c41eab06fdc19f2073ac1a310778018a807398ca01ee33372e0074bccd01ba43650085322041cbb0e8071f007818e2 0x41b34079f819a707a812b81e7f07eac1e3407ec53901c6b071b01f60076c41aef076cc7b81af1060bc1b796fd22116c00d8744041ee0181ba40085426041abe54a963a055fc2ec1ef300cb752047900329d5811ec0019bd067a43d5be41afb06c98007df01ef807dc95e969518c9a0197907bcda846b83a81ef506dc01eba07db4b801b7207dac1ab8069981c2046207e90243f07d941ebd43e07bf41efb06df90f5be17ec19e707ec9cd419be5b806480f9418617620609418fb43b008fc1bb206b752961b04a8c1cfe3b900b80dd01f661318ac12310ad075948a0af81901f35074f01d66006321505b84afc18af1ae074f5dbc9064ac1ef307db4c882a81eea062a9fac18ab0ae06dac1eb407ad58f81ab407ae81fac101b6d06ac8223b0b207d98ae01f680018b46a407bad0ec1f6707df81f650b107cfd5d41eb785ca92a046321001ba1079ac1d2b07ea01f6332107ea82bd6c09915cc2b0a91ec001d4c9810085324041de1062b5fca9d718ec12f5066d01eb962107accafd52484281071ccbf0bf80064901901b20079a81973065079b41e6c0c8cc1ba6852b61b041cbc07ccc1c2016b2eb2bd5a20018ab3c1cfc072e85bc407dd41d7b077fa12a58a81))) (cond (Nat.blt j 38) (cond (Nat.blt j 36) 0x1181ded0003261581a8c852a06a32152815a20718968c1db4077941ebb5b507ff5aa01de96a9a4c952a041e7032c076c8b8c7e0063813b7b60a607afc1b47c07e0ca84c97e418c1bf207af01fb4141f236721f7061d4183922f06eb4032a14c152b4ab22973e069a01f60072981fa1079c41f62072b419eda5c874a05e981ff9072bd6c6e1398ec101188c07f841f3d07edd6fd7a92a0ab4de81aab6e612f06ed41efe073b01ff5069b41ff607fdd6bc40c49c585a964a04076506f85f07cf96f81f320fa010b50ac1bf2000321d40163b0689ddd6169d0a81a74c63b05ef4ca11e7fb2a5a41c74e63b043fb1d60100196b07ac50bc1eb44e107ac82a5c820107f8d3d93f14b12ad2b050fb731067d41feb0698568c1a34070c0e901c77c84e63b041b6807dc43fb21601069a81f31232066f01c7ca5db74a041e66073a4000c98520419fc06ec905af101d3f075801d3e00b9753041c61064e801d480012f106e88007ee81c62073e9d4b186c12bd1f106fd01f79079e41a3007de01d20a8db95a041fbf07f801fe157907bced5398ec1181a761330da54280489419b854cb93a0437294a0106eed4aa4c681001c6e078c773fad68107ce0880eb08940201938 (cond (Nat.blt j 37) 0x4032a550163e07fcd3b4006100c8524045b87e4320842017a15e3077d01a2407a8c307ec16b56bd0894d93a55e08e818e607d9c19b0063a4196d07fe032a14a0127107fd45bc1d3206eb807f507bfc8dc18b57f607ea41ff607fd0207ee41bf70c18b60a0ecb5f336e07ac41fa10018700649819b83a10075f1101e33062f772bae2c1edca7590418ef401dff001dfc0639002a1d4c1063942827084061e0182007fa01feb07d800065d41dfc079801967001ef11018af062fc31d4c601078b01973077e01e3e0638819650028315e94661398ec1063a018bc073981e2a062f4007099a981fe8262241ff9066b41f753a406fadfd01dec1914931ea5b4071d16d447e922b062e93801e7c33fa4c852a041dfa0a0b9799e901ce408196f46a06edc193e006061c018b707d94007dfd5f01de257e07a80fc52e159e9f21528122807cd4193b6b60a0ac1ce15e350006097b7214e41077c4e9829d4c60107eb1ab81fbe2b71c1f7b578076f9ca95e81e7c0a0a1485ac81fbf4b507eec046b078a41fbd2b62003721541edc543904407de15d59815dc1ded4fe07ef2a3150a8107edd6a60a54c681007f86d5d981db9077a8dfcba4cc4cc8afc1eaffe6521905ab82821 0x177a079b13801c2d00954350402d50d4107ce818fe7671b56fd064ec506fd46d0ba9d9419b26a507bf4bb01b366b57ab0070d854280420a2801ff976672f76a07df4192e07bd5cb4287206066d67e52d01e841f3707cf818fb76407cd9d8cadc03721c011b00e907bcdd85dfc2870d8eba5a05a8c192c060b42f9532a4e810e32e2015d149d6d92d81f3a76007e946b81db707c803294c60106fb41f2407bf819aa07bf01ef50a0b41fa500283206fc8e88e8c28341c1fec5e96543109041fe45ea36473200cb87004036e1c8143b363879631a061e50c68173a737271068ec287423607fb019e77af7765bf2bc76507cb0d881f2b26d5205af07dfc19f000182d07cdc1fe1062c0cbc1eb9331068e99c58ec007de81ee9064d81901bb150186d06a089b8895ed81e29078e8fbcce4e84cbcbd41eff32e0e66ff60007f91785ab01fe107b91dcd78c1e393eec8da65a055a41ff4ca8d65b0440a0a0282a07ef4cedca61e58c28172ceda630905be819fc201f24001bad0818fa28283e63901c8832a1ca010fca8780402ea15c107bd21e550a8107af1bd01ffd27f00cb956049b01efd063b7b6d50e41cafdb5a040063c4283506387236e968107adc9ea1e950a81)) (cond (Nat.blt j 39) 0x1001a217b6531a60b041ea775e00a5435041f76739065dc7c1e801d233267a100a8546056dc7c01f3a27687a432a0690ad86c1078e949c007df81f267a407ee01f2f0a1c0da41df731ec13a595240cfa4fa8f3eb3ec079c50d81ea24f607afc1f72c87e65b0418b7065c819e7070bcc881da6067a419b107cdc18214ba063bd2ec1e7c078e8047d5230c28b600cba80041e7d07e881cfc079b81970079fc1f6f00507ea41cf85e9063cc0150c8015ad07fd81ffb0a2b57ac28345280a973080548001cc404116222f000194c541079e41f69064b41f680628d6c0196a53a0a2a41cf65625bca8dc74a041ff607de148c28af4fc0a0f53f400765318044e801d4c4810a6079a81e6f7ed06d8424723741e407dcddf1aac1f72079cc1fa85600a1dc1da10a2ad4e828ac0a2b4286066507ee41f6b07efd3a803bb3bc32f07ce4480283f063c44b01e7207aa436640a2b02825070f5ce613254a81001fe207c881f28a4d952a041eae000372a14106ef41b01bbf0719c407dac1ef307a841b81fa5064d428250a0f428797e707db81fb206cec18e40a0e9ec03133429531a05ec17e0077b079b41f3d06484187752e1b25363b63b4001ff75f46bf5f64694ef1019e5 (cond (Nat.blt j 40) 0x400002bc100000bf040261d8c1009876504032e5841edcb60907b72d8641edcb62907b72d8e41edcb64907b72d964100dcb650772fa9ac1dcbeb6b0772fb1ac1dcbed6b07fb72da4100edcb30403b72d4100b97610402e6184100c98610402dd80c100b86030402e580c100b76130402e184c100b96130402dd88c100b96230402dd8cc100b86330402e58cc100b76430402e190c100b9643042d90ca0100b965307b72dda41edcb86907b7190e417280432108041d884201edc6219049c46a93e43d41e74239079d61d6582c13a773f760079e01e79079e81e7b3e03a80a0f47b0df8283606ae81f40372e1c14fe06fd01e7d00c8751041d01c2d068f402e980c13f90640738c1fac48283e63b07a85c95c981f3e63d07cfd2c0029d51012e75352c5d827ec0a3a828637b00a3a1dd01fe707f958f9ddd9b03a19bc007e85eb828e920287c11e801f660a222c07cf8f0c1d2e4a200a8426051f99b59b9a801f60061b9dc44a01ff206cd95d002d785db579c287d0a1f8007f881f3f0a3955c8287c0670a1ec1fe4529631a047dde9d9f4295ea3b6950e4107ce403729581067329061cc499ef50c40077d83801f6e6676e066456f07ef836a5ca010a380286e 0x40000000f04000007c1000002f0400000fc1000005f0400001bc1000007f04000023c1))))))

theorem ok : empty (outer blk 41 700 42 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H4 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H4]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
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
