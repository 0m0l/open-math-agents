import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1

-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2: part 2 of the decision list in reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,true)],[(1690,false),(2236,false)],[(1690,false)],[(1400,true)],[(564,false),(3567,false)],[(564,true)]]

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
  (cond (Nat.blt j 21) (cond (Nat.blt j 10) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x550a586c175ba94a0421d50a01003fb2e2010e30ecb848072e758ec10a8fd631090772a48641ecafd6b043b2a6201002e1d52010b87428052554032dfb5ac1cbeda7a041d69d358ec10210a586c1da6421904021509814216e99281008742604032e14810872108043fb216014400c8752804321d52010a6754962b0421484201054210805d0a586c10c87428061d2e8ec187ba64a0772e8c641fedba390590a8c6c1076859642a076e590e4101a06b7c18400765308041d94c60147fb54c241a96da5b072ebb56c1da53109065ae94e8103698c424174ba63a0612e98e8175ba63a0586421d4ca01532961b042ea54e01b7d953a046f65321905d2594e81fda965907fb659641113156187036a7d96c163b2ff6ac14321fb5ac14bb58c4241974d63b040063fecba6907fb584241fed6309065cb586c1a92d61b05d2ea4a8184ba92a043b6dd20100cb84206dd758ec10fec8480421d4c601c8eda7a0723b65e81531960b07d94c4241a7d953a07b67d96c1036e584241961ba0b043b6e6201fedba090400cb8758042e1d4a01cbda98a05d4a586c1da9610904026e5f596c10ecb98807fb594241cbaed6b0400b9742804025d0881dcb97690432e50a01 0x402990141cb9da6b0402984041dcba10907fb6842417421d0ca0108742080449dd0e586c1c87da6b04150c42010843108043b721201754963b06132e4e8184c963a042fc2f5094c42810cb95480614e586c1753961b0654ee86c100875360421d4c20112e84c953a0421cc4201c9da65a04025cc4c1a65321906e4f686c112d16cc96da5b07fb6e9641eda530905d2e94e8100021d5101874963b0431d0ca0107431080610ee86c1fa643190650ee86c1fa94319043210ca0106e06d0dc875807b67e9ac1c8d964a04087c964a061f2d9281c96da3b0592e8c681feda319040feda96904036ea40100da96507f6a58e41a96d43b0429c3d52282f01d90ca01da87649061dae92c10eda8280772e90e41cbaed4b060a90c681ed43109040829641a0432590a01a64d31b0725bb4ec1fed31090400feca88043fb26201241f081cb85ca94a04b0003b2610100eca8407b23f5ac1c94ed3b072a7b5ac10fecb5806d72a5281b5c942a076a508641021f2e528112275cb94a043b21d601942da1b07b3ea6281c7ed94a043fb1d6010002990d410da6328040190c881001f9e0ba6328040190c801002bc2aea57586c1a94d63b06dd358ec10ba9548043b6dd601) (cond (Nat.blt j 3) 0x10e875280432dd4a010e3005310205700975130482212611bd1f0da643190698f506c11269876409061dbb52c1006410007fb504241005b42802ea54a01072002b43a1d2ea4e810ae0730043104042a81cf6a4c86410af004320004029d054106a16d16b0b01690b20b300da955042d078b694c82410b60be0b8dcba519046e2e4f546c100a751107fb54424108751080400ed224cbda97a0488432e10a010cb7428041882dc2e21eea528117d0097543042e00150c8011b5009753304f06c0731a012f63a310a040298c1410e20720730741002590c010096437042b800c94328040250c8814144861f1fedba490439438c2c190ee86c1edbfa6b07276d928102e5768ec10a03d00018daeda6109042990ca011701b4fed64390650a986c1943a61b0560094320042e50ca01759432a0478b2e7592c1087520806e57592c10cb93280432e54a013d4a4c428101a6c585cc8da97a05d78010c408179f0610874108043f818418c19019819c5d01a45d41ac1a212e54e8115edcb9659072e7596c1176d6532190401bb698c64100eda65045ac5f7fb6e9a41b93d61b046bc000dba6305f74ba61a04180029840c116c2418418018c6ac190188000a964007fb699241 (cond (Nat.blt j 4) 0x4000ba93204400913027a2ac131b92d61b04afc01ad1ae1c32cac49130fda931904aa4a8ca90ac802ad2762ab2e82a8000372e441135fedb96907698c8641181b888ae7298e81849310a04a8ff58c86410cb8408041c4a947f08808848880111b8da97a043a842cc932a61b04017e203b6e12012a21f800dcb80041affb2e5a41279fed631904a8721f58ec12a213ca73d61b04084ba93a0612e4ca8107f007f48ac2e9d0a010a700edba5043b6a62012a31730660eedcb9649042590ca010c4884f49884904947c048449d51e70a51e512a1e312dda95319048f03a83b43b000fe13d13a065843961b041ac2941982e10ca01dcb9549048e04a019c2e544201402e4c42012b72e50e4106000ba946041f82e90ca0127a0eb8758077290c641cb8d64b06e32a5281b8eca4a042b05f000af0a10b00b1b9ca64a042ea4ca012730a94372a4c641dcb876904a1bb1b51ba0372e4c6411b5009731105d64c42810094313048d43e42e1d42010c87508043a1d42010a4cb9ed6b061fb59281dcb8739061f2992810a21a9fd64319042946b541aedca951904026800cb98404032e5d0123f061442ec3e83dc18950dd86c1169da94319040150c8810760781f507c07a 0x11f6749632a0402f61fa705f0299e07653280422af0602b02242eb12a2ed0b72ef3392f103f698c6410badca6319044f8cd9d658ca812ed1b013885ca64a044ec98661d9064113d13f3549904281a65d43b042e994a01005181a082401d90d0126023d0003b61841276e58c641b96d43b04218c4201006431307fb50c64186e643a0403b591c100258c42010b2cbad63b0403698cc140af7725d52411e0da9754904584032e5d8106a0ba971804bcc5825d758ec1b95d63b045e44409c61ee98e812711e52ac0eb2ae078fed931904abcbe4cacac4030ca984281529610a05d65842811700cb750805d6e8ca810079c6ad9fed651906a5f596c1a9d653a04cc82ea5d201643b46a4b91e00a961304b8b72e98641021dae4ec100b9635045981d8c42010fa13200632110402a50d4194ba93a061eea4e81da962190448c5f03ccbbc32dd0201121749610a05d2588281fda961907fb6586412be3c6ec210c820117b00c87440765d0c641437651a04bb36a5946412712b485cb94a06172e4e81532610b042150ca01085310804aaa5d50c641db753190432dd5201005c418cafdcdb876190442e12b0974d62b07fb5882410099c321cca0116b327610a04150c8201))) (cond (Nat.blt j 7) (cond (Nat.blt j 6) 0x10cb9648044c8db64a07236992812362e3003b72160100edc84043b61d601188cbfb6d86412be00b9613061f69928127b07127d973b61b0428c000dcb63061f6d928185cb64a049d84a41b04901d84acb965ba1b044b01f9d4ee86c13b63b112601e2c9a325f69ac1b97da6b040325d4813f10edc75807fb6e8641220876ba1b04b8c4acb841808825cee86c127e062008743404aa4dd31f6d92812ab1fe0098ffb699641239feda619048848882e98420100a7613043832eb592c1236859610a045b8f9032e1420143a651a06e5f592c10b772e7594e81743a61b043c1d37b0f178695d4e986c17c02ac00da96304ab0036a4cc10bf00d98610432e58a0107107d6c2ea5d6010cb9758076a5d864100da97507f6a5da41da97649043c0de4a98ad80190c5c117f20efb25fb5ac197ba64a04325cca010c97438076a5cc6410074313040120fed641906a5f58ec1a97d64b06165cca8109743280432e14a010b2da74319041ea16e9d28107b0b50b40054313045a0cfb69d4c6410ba754804008bfc2a86f8694598060d94ea8bc4b087541804b8c8e02cc0150c4411fb0a90065103042a45f36e5d46410cb974804ce82ab6994c6413340ba654804cc9509842c10bf 0x11f3849320a0401c4ad524c828128cb4cdb953190421cc82012aa0087534040291ff6e4c864100db93304036e58c106113412300d98360438848c32e5ca016ffb60c6410097321041e820b11f60fb3f81b412a1651e100d9d5447d566c00a81f30a93352a8975ba1b042b86c802e1d141541ccbccbd83a46c21cee86c100cd43610ca0117b008432405da10ca812f30842108041d8842010b11eb07a3c446d2befedb769042980372dcc10a4079065006c84884b862a308ae828c2846fca905903c88bc4bcbac4e4ba4ab8c94ab09c402bd1c36984201077b9da63a04fbc60ef200361d101280dcba64904af4dec1fae1f69ac10720edb8580403b6e1010e90cb973804188401b0a76a5a90ca81331335333036e5886410f412000a631104c9c5b9da64a05f3b42782b916c1f316716e2efdb9651904dfcadcfe9216a549632a04fd0b889849b8028ad801d0c9012f10075423048f4fc48f89ac9e4025948010c9cc42751fd3271250e8224b96d41b043a089401eb1cb9cd88ac0ec8b0e4009c09c89994a50c2812ae643a10b0402ea009743104abb6e50c641b96da1b050f0aa402590801642a10b058ca842c12a80b401923868bf0590be81e6a590c641238) (cond (Nat.blt j 8) 0x44ed2ccf80de8a982f944b01630bf22816200dca63045fa96319054edfa98a061f6e5a8112701f3aa46a4a50d87548048e4e97fb61da413a70ed8548053d0ea613298e8184ba53a07fb694e413b4849653a048b92e65d6e8ec11281a422f3a537c1a83d032f85db63a04000976570458858e125d4e810cb965804d4f74f81294a136827412a876ba3b065d2e8ec112f2321f412e963ba1b04488f00c97540571656151d842815049990c9540804361502013a1600361d5010b8fa63219058cae82c132087db63a0400fadb97619076e5d8e41db974390489479c2e9cca011a3854963b0461e14f21e073a610a048eae5358ec1153d4e429730a041d8b42724db45906bc4990a54c681003ec3e88fc4b929cf90ab97d63b065ee98e8123422812f849632a04325d52010c97428041bd509d86c1427610a0421508201004aa125cca811272bb22c47117d00010c8581077438751a040210c4c1d984319048d610e4c6c10064315045bc6a8019084419876319046a460f70f80c2ec8b07c89d43e83e51d002a5d1411ea3b01281231220fd1210ff001d8c8201082f52ace0ba1c7d07e11940369147dc603725d46411712879849c6f021d502011129c2e4d9a4cae86c1 (cond (Nat.blt j 9) 0x4e9c59401eafeda639050807a0aa802a58cc10a631080402a594c14333220b11272722be549610a042e8c42015674354773b43e1011e8ffb2df69ac11671621b816332716900a9617040298844122ffeda43907fb6886411a758a9001d94d010af876da3b076e594e410065313054a80368c9c100a931104cdc9c84854962b04900875460404e25203a375ba64a06e57692c152564a310a04ef5d6590a81529640a04ee004f83ff0f03f6546310a059749652a047f8ff994a8c6c1b95d32b0425484201004d88b10f10b0fdae5368ec10e94b54f00e8754804a915fcfc0fccfd853ebfecba19072eb546c116546f1f81353ec3f658e8996d4b44d325bb56c178dac02cafc91f636f3ea3f34c7d50a58c28117513f543b5952015243e6d653209058ee8428152774b653a06132d8e8112ccb6ed5b056363004ed8cb686c13bf007632a51b044e3fb6946413bc3f43f3062549310a050a4c428126d3e63bc228749532a04007d1e612333f3ba3e4b74da3b04f890a584281224b9da65a0458ff6e5864112cb96d51b050a54c2814f0e8fdb7a04ec594e842c153d632a043fa10a014f184ed53a043dccbc1d944201021f2e5a81592b6a5950e41007654204052952a 0x113526426314680613d1d0f480180043202041d9082011989c8e56c51e0e906884c8984980324c820117cc9da63a044e18cae86c1437c9db63a0401a54c5f8024c8101759320a046d0db4024c40013bb1e40ba910804a2a61a53e31a72f117e17f00765320509a5d4c864107b0053202050f0025d48c10cbe41b41e84961dbb4ec159689807b71907f57d5a4005acad05b91f85c85d9288b910b829cdb5762400eda35056c61fb69a8133f036e5d4e4127b1753f517427a327651a0400eafedb939045d15fa1da4cac11a41b506706036e20ba76a5d4641da9753907f6a5d641238da9763904fb45b56c8ca4bac9c91f53bc499ce99468123fdcba659044cc01220097435076a5d0e410cb971804eac02e5cd813372e98e4132d1fe7482e30610ef06306456dcbaed3b04197fb4c864137a2b5142e5d524cac1067da65439055914e09dc1a5498c4281420014911e41a4027926da63d51b051e11883258ca012675a152143b4be46426626526457c2e90710ae3bb00c351814ecbc055752a757357457646b5ac5ad2eb371b73d51b055e8bf4b9d5fc2b16b8ee723aa5e81a96ed5b0402b15e22b02a632b849610a04aec9e8c882e9d02012b984ba32a05d2e8ca81)))) (cond (Nat.blt j 15) (cond (Nat.blt j 12) (cond (Nat.blt j 11) 0x154cb93a07176e4e810edc54804008f80eb07e14a418d49d4a149188c03be0670ca8c361cca0117b3a32c017b87db93a0402e591c13b94ff52227c52452100181a329610a04dd402a58541375415a8aa03c88e0aa4fe08ec95214ff4fc0c87538040321d50107d0c8532804443ea4c86411fb6fea6c14f24f33e753426b4f8169003981a032e58e012323bb014d53d89b08d0ca89a194f026b00a9103064ca842c100a643705cca442c15f60cb7328053b2df698e8146263e00036a58412a33733e73e846236e372da9631904da802a58dc136b2b0329620a058b51b539824eb3742ed4682ee2ef42c36301880ee11a8df8021d08813a237c17f33e00a97370403a1074320804db06e01b84d9d32e4e814e8a96321904ba1094ea079431d042014e44e533b5e03bd4e14a6278974a61b0401652a716700b9735049ac5ccce8025cc881009632204ddce8cde0d921525cec11620cb85480492a16ea4e812ce9ccc8000b983604dd402ea0c811e300984310402a10c4152952752517d4b54f0126289f04ec4e496321b526116916a1ae859320a054c9d86c132f1a637d26e085320804de212e9ce8185ba63a04ca18e5cca986c13a10973208045b0023c5b447b3a71a5 0x185b932a056bcac4321482015ab2630c3ad2812956816ec8e25d298ec126472930057f257fd4dd4e54ed4d52f12e19a198c03343334783683650b25ed43734db8dc96ad1bd6a21ee58e813e64b6dcb961907698c82413a800ecb8404ccd51d8ca810ec8508043578008543605380e9800e047547a5755b022d12c23a6ff427310a0400763ea32946e4e833b00a9735050b02e5cca01003990acfdd315a0d284fa898c2b90d88a02d823e83260e146b0bf3380be00c9d0f02f42d82f806ee1dbc138ccd802a58d411f922520026c47f63300b9734043e4025cc8c127b267547320a0476e900b875405bab72e10e410b8540804f9c2e108201165842931b059940474143f402ea598100cba63044c4298c820143242947a62a62500bd8ea4bd50950e88c83c405ab5366e06be349e44cc032dd501190b212e58e8107a22f006320204ed478c2e58820123a6600e8962a31b049a802e70e50612e80b9320805f1e354ba93a0432d5020101aec032ea5c14746b300b8763041e8eb13c8032e4c813ad4be00c943504eb402e50d4100ca946061dae52c10ca4328055f0be0019040c135aa0ae93e50948f4aecb88b848f8ad872f20c97538041b01e01b4f90f94314c8201) (cond (Nat.blt j 13) 0x1b5da63a0400b113b099bd9b516158060372e9064166f963a41b061da90ec147503724c86415a40ffb94c93b043fc3a8cc9999c005813e83a5995d0a9133248cb93219043f04891b83f57b97bd1c01f5ad03b6d960132f4e262f932da1b06d8f686c15d8b2dd364ec1854b63b055c4ad0acc017c24bfc0fa97619061da4c6c1876a31b04de83cd3f58cd791aa8c9919258e842c13c1c8d854b93b048b4ab55a909d8c281009c818c2c8746242246026e5ab1736ec076410804c842b65928c6c154b962a042e590a0125098c42812a600ac0c8c0258c4412360686284f20e800dca33059f8be9e7c400754310615328ec12212a153e2a0011a96ee16e5928133201e07e5e74a83682eb0e236900db97707ea5cc6414710d9732804006314073406d73616637c430260451b83a41bc2e14820106326b859432a04e8d6c8e913d8ea8a8c04e2293919e019d786164c428100953130551cc428143e0ba54080454251672e706c06d00eba630508c5ec5f15891f939803b699c16704d2999d55474395298ca8158036033f4a413b42534042287b932a0508da84b3ff1612e106606733f3fe963a61b065ca986c153b527610a050f85b4cf9446e33f973a61b0612e5ca81 (cond (Nat.blt j 14) 0x147da965319042e595201012cc1c03dd3bdca5a8002590d4107166d74b963a05a008754205db51b46d616e58e814fe1801d94501522dcb761905c3fc4ff7599917bb53b7a51314f34fa3e2413de596842c1566327650a050805ec5f000c24f036612e1f47b946c66b5e76681f83ff564014883e10e42c958c5c4ff9edc8f45e4517a6633be002ea5ce014bc1d48046b13fc5e662a1774f96682ded9dfc4ad3d199de913c3ea59464116e7b4b73da1b045d98fcee8053d53e7b24254e800dcb77053a056631275e37b272817b7a57b47b77a64f8fed62190404e733d125d97321905ebdc95984d6234e54e47b47a27b1013a139d3a42e594e014eb77675b963a050e771d4c6414ee0ec7548072fb65e81ecfda7a05bf400097545058e58d81f2a5d0c6414be0ecb85805cb4ec434ec5f8c87d96b052e12e5dd9ea1cb804e7876b91b04db7fb6e464100fd42e5d520100b9752042e5d4a0100b9754042e5d4e01dca97690402e9d58100b7650046a1bc82e12d42e54ca010735370f50726735fe33c1fb3615210b96108043a432d4ca0141990cc8ccd894cd0cd480b9632805af5aeaa590864187b964a052a5880df9be819d52e58e8156354ec04a57e83b6d5201375 0x42d50820113401890788288025d8dc11a62300f77647626055edda96439048980259050156c4b72dd8e4101290b8d0a50a84d0314990f84010840013bd1293c06e8007543305c8c01801d905010ff1200b92d7f1fbc1b8ee448a1d2e4ec109eac1a400b21c5c1e9ceb0185d0a442c1668010dd8428157e0043100043fc53b34267e9854ba3b05f983754ba3b045a9e84e99b3a566300edde8cbc07014ec018c41012b85383660065303057c1f8cb5f20fa32d52d35d6e592813b301f88790d8ccc94dc087edb6a042011b8ab55ac7a440609d552e09fc4c3b65346e6601d4be1acc185f00406215c818d65d68c6c1008237537610a04014c40013230c51e16ad6ae43c0e36b974b632a05abc052d2ba3397dede5968c6c100fc83c5be1789901f9c01d94d810065323054a25a994e812c02a595c12eaa953219072e7696c14002ecb7da64a05bbc38caac2e59020101499fcdd24c42815b600a9313053f1bad3f8d963a51b05ee8dfcb85abca78867c0150b6876951b042da1da946c106e42e5315b1dcb9519041bb72e442416764f61ac1aa4f81ad1b15776e52bc194ca442c1532a10b05d2e54e81b7da53a05f9c04a27b0b75da3b05f95d2e4ca8167267b))) (cond (Nat.blt j 18) (cond (Nat.blt j 16) 0x136e6f06b766d095432805ac418636a906295791dd5c957f1c9dca1ca772e50641729722529410a0418ae6bb1f4dca9549047b0183401e85343f060acce818271d98d3f9cd58e8182f097bdda588911f800fa18f40194c5c1fed6539058c95a1cb98f1b8dcb11d65d6986c1953a61b056e5da418657600040076322047c42061e90fc2d9dbc187f5325b701da487660af73d0189435f91ef256dc7fc87603e05ed061e1b946a95d63b041829630627060a19e018230179212e5ce81632061cdcca586c16b01fb43822543906089b858b589372a54e4167406095ffc182400ba5d896bdcfd589f01cd94a96b86d80061b9685ce1d95cd54a16b401217397347360002ea58411304ebdca961905ff818418b3062d0182000b8752040372e141062cdbb53cddf96d96dca12f7345f70b54328057adcc19d18edee58c4ff0d39ee12feca619050521157a42e1cca0187ca63a076a1cc6417bb2c0da8761907721d864121ee001bc23d67d5a42e5d987639076a1d8e41dc87639041826cbed98a05ecc3b2dd601ecfda8a0547aa2e61d08641102dd0ca0173bb7ca94a0598c0dcb74390661d0c6410b7420804190c420113a987643904500021d9141b5c874a042dd90a01 (cond (Nat.blt j 17) 0x512ed3b173c57223a01ecda815c5ea1e9c291ab5ef018a26bf0097317043630975a63b048dd2ddf9c023a6b06a34e800182206091ac4b77f0dee10e025fe62d6af417819f4400d998a818ef7a001ecd69d8ad69807b577943577a098a8d918a018ed77e00da8025d05416aa4e267d675061e59e4025c8441549210a05a899e418aa061bdba8021d4901061d0ccc1879dca9529041879001e86ac8c99cdeec1ddcee58681061c8af4187c061f418f56a001e9d68c29d0ca010ab0074322053c5f902f9f84ea81d0842016a875bb57b0187c6a9063855ddcb9ec5bc1c98025d4541381861060f8698019081c11819266ae0649c19286b0b8c964a05d85cf1b8f7250c6416e8b8ec94a05abbb27f5ac1060a4182100685c90f1d9f1c83ea5d4e41975a64b04fdfe99086417724fdd87fa6b05ce07b03f614a012007e77e819aec05a9178859632a0418fa061d8361d4a016be6fb3f40ed85280450609036716722ff063d1adf6e5d524101ca5bd2176992810bf45ef5d9ddb9dbdec9bfc006481dad9adc9cc899b8023f636063fc591edcb963904032e59417681f673866c0097633056c372d8c641009761304cd949d6f19a94e5a91a9498d9f94a18dc67697a80a2 0x100dcb610724f686c17bf060fd1c019ac060f4183652d6787b500f6751e96a400ba970043cc182b72576f060b9fc82994f4cf9fcd8d9bcc67287f15e35e27fa060bcff819766ff065f6132e4a81749651a040359454106585ba1f7f807b4a90669c1831068673849532a040061cdc883060d94999ca1f2e4e817ad066c1b8dbe41e03a818e60001cc84410756e16e7060a402e1d1c1065cedcf586c1065b01967066b0197573ba61a041965fda61090400c26fb3b05f14fe060b805b57eb27d067060b53f4053c09731080426f85b35b20ba15dedfac197a0cea0ec12d00061a1799794eac193f77a061f023a74b35eb6f05e90659400065107049065fe5ee9968101af019a5746ccaa0025d4d4174b973a047b802a5d5413a0064b818e000965150456ef37c7d9a0e8c6e199ddc9cbbf5944241da651090418b70ca65380418bb03fb69da4119f9dad1695ef0c342b0d85989db4029d0d41b8da73a072eb596c17b53b2f69d2816ba391a8f7ec0002e595011ad06499feaa5fd96c1edaf65b04bc019360cef2df699681679015effb698241532a61b0428002950d41b8da53a05cff2f6952816af951a60b0432d0ca012a343b951a05ef800a247319adc22617ea)) (cond (Nat.blt j 19) 0x12761c18712fe83b961a054ee5868106294320c42017260eb00c873406172dce81061cd7c4063a5ff067c1888197a0608569418e50638c353262406284b982061bc18ad062b819780608818b06260608c04fb664534061c8bfd4a94dd480bed484fb14894901822019800325cc810e8732ba1b04031d0d4100b74350402dd4dc100c974605fdc776b84cb73a04186a061b15325ce81c8db75a04d8cdbf176dce81061bc314c42010018a50619b236dd2817a706289785bcdbc000b9061f04b94e81926087543804192f065812f51c9dcccc61fb71a810cb8328041a419e74b14c18314b65eb4353e8060fc1862381b0557e06a62f0685ec065e4fac19bd061c419be5ef5697befa6510905946e82c17ee0db6538040113ed7a00298c0c1066e372e8c2415e94bc5eb538061a0063e0cb97080418362ba97a310a0418387fc1818a0060ec183c7fd060a81831060c94bc4066d03061941867247567a954219041938060f5ee01833060f0183f061801862065bc1863060980533060f8183b060c98f9394ebdf9539c006198186447506188183b5327e77ba019e87b9aa47060c5cac18340ac5634b1060dd8f00298c5414e206094182c060b4eb14a91bd1b21324ca81 (cond (Nat.blt j 20) 0x419b7062b418ab0dfc01833062a4193077fc8da94a04197066c0018ee064a5699d5298ec136fcbda75a041a760cdf002e5cc8106a06c00de4da1edccf4ddced96bd52e4ca8101f8dac5ac9acc193829ae5af418f60b7310804ce949cc42817b8063c4606998dac18201e4066ac032e1d810c18e637136e7ab7aeb7ca63a0419ae01f8dad4182d008743605ae9ffdae019ac060800dcb853904deccb93815e0cbcdb018e07e106091fac0009873104db801d0c801135da73219061d258ac1da974290439402e5d10100ba7460418737bf5018b8062e55c152e5ce8117c3dfa0dc002e1cd010b85328042e0c4201062f02d4c42011c3b2d5201cbeda8a072faa6281a83d61b06a5fb5ac1067dc0b5ca73a072d758ec1ca7ed6b05df003ef065bc19f985b973a0419eb7383af067e8ebb23b69681067ae94f586c1067bc07a57e87e97a606395cd1ec0192672d149c819e80668323b69281067a290f586c1067b00063b42d18e01a243f40630b67715be3f285b974a0418a27307e401de9d9403b6e541063abfb65da41068832f65d281067f5e0e036c190ee586815ae1c187d5afc8db73a052061f400639c186b625067f14ed89cdc419fa6d8a0fa0da51bc032dd581 0x16206213e83ec624005887064aee5fb5ac106b98183872672706a8019bd72a6235e884c973a042843254ca0106ab5095ba73a0723ae5681460001aa1060a9eac036984c1a63d61b05de05ad4a4198a168065fd615cd0025d50816f5064f0254c420195ba63a0418e6064841ab0001984c8da75a04193306a84193584ca73a041a674a2063f97dc1aad6605ea063fd7cc1abe5725f5010d832150a010d7c52818f97d40060a1bd9bdc1821069c11f616e9ce81069f1ef10cc1a7e0a70a600182b065adec8a06099bd1bd5bd81a6e065ec19ab061d49201964725064a5ecc02e9d101060c45069cc2a029f27b6928100da945041a23062d019a935ede9d7586c1061a9c940069a9bcc1a215e785c974a0418687b4001920381a29062ec1aad01be05bdfd418ff06ab01a28004d1ae018ef13f063e003729cc1069a818b7643d61b0426bf063f1be01a256bd063b81a7d004d72769d2812858418aa7ad43ba61a050e5d4681060c8183f543961b0418e96f9064881a78751a60b06e57586c1063a0ca544281062e006ef16fc97d64b05b94085ca74a072369d28167001ed81a7f2e52e62e72e92eb4600ba532804a064f048da9c18be062f418e77e30629c03590d41))))) (cond (Nat.blt j 32) (cond (Nat.blt j 26) (cond (Nat.blt j 23) (cond (Nat.blt j 22) 0x5d4ee46c1066c4046f33b066b419ab06be4183d060d07946a6543190419273371801b4a975439041a6a06a956dc183a167241894c84e4ad86c46c83b6dce0106afedd7686c11b60648ea594424100180184188584006c9b6a588241da9630905e13e00197072a065f949d5d03b720e010668018314af00cb832041aed100210c8816aa065f4c6ac76e36806bd8e3d8f97d52941976065ddd0ae86c133806ba8006ac45a4580196d4c1974065d60cae86c1c63da1b04806bc8a961a50b057a57c10f1283fb6942412ef4b42be064f61318ca813a52ed6a55af06abb72d84241a97531904bf8197906b881970742b61b04039012f017d5cd8da01a3b301af47e706babea584241961a10b065868c2c1961a40b04186706bb802e5d9410db96580402e5948147206593fb68c241dcba40905bf41ae733a33b375377066e5a890d81a27066dda8c183653c3ad27c379062a96b01968063a50b08b1296a5cc86413ef47762b3233f30002588541832961b040258c5410e90ba8328041c01ae806289ca01ae15c1961065f019620943108057e17857992987ed2b8308183b064b4192c060c97fd7f8192e06af407294f673473006a881831065b419bf06ba1ea5cb01825 0x12af975a62b041b6406dec196f263531a60b048c81aea46c0dc81d0a986c10c8948c806fc46d66f062f41b6522e2280170618019b642b951a043b6d0a01b4d653a06d3694e8106d8088c0066e5c8d6f5dd019e7062dc187b067a850819e01cde5be0196a06cdd22231f54cdd807ec6eb57f1b02d1a65e8842811bb631a10b056f819e01c8d48d81abf067b08dc856900182b0ba97280418391dbc5a8e12e58a8106be5ce18ca882c1066e419bcfeda209046d6e4b686c122f23006ae419e6231b95da2b0558806ed06ad41a7e06afc1ab7064fcdb81af3066d468d8c6942c10678c1d419d88c196fb96da5b05ca54c68106be2994c424100182f06cc81ac196d3b6066cdbcd6b41a6f6f40629cda11f4ee0ffdb9819b40619dba0da419bb064e81b27069ec186b427651a0531f2064d6995086414cd90026400621000401884081987610904018c400100631020661d8c2410603818aa06cc41b2f47e34182606ca4184025840c10610620630658c19189819a8066a45d419c1a1ba568dcb41a20627067f92ddba83b6e0e01061f0fccb88bb17f81ab1332181823111853ada809b52f822ed436069b59c97c8da8192f43a001a6f5bc060fcbd0ca4ef0becbfc19a9) (cond (Nat.blt j 24) 0x10ef068c43c003ea5941069dc19e806a9c1ae1067d81aa542990c42414a3101b3401fa49c01a20068a419eb06de019e906f84590187c6ed7ec067d1288193a06ccd0c6982c1529431a040068a01b657e626d067f49e019e806dd418fc066c019ea06bdddb0193f4aa4b06c1b2a06cc1d06ecdc065dc1ba1010b50bc1ae63bf0001d90c0106998ef4d6a1007543704fdc1a2f2b706cac0259514123500974330418b906cacbc01afe06cb1b841b2206cb4029d0c4106c8d88440c25fe0688419ab3ba001b3d7be265067d49441b6d01cac4062cc19eb7a4018d5b816b40358c4c106a8802a6972a31b0419f9fda3109041a2163177f062b806f806b901aff681b367b723e7b6067bbfb698a415f106d9419b77b90649d7e09109a1288af41b7306094197e6be2265ab006531505b99d2994e8172e063dc1a006c1873063a4197d067841b3b063b019ff00d6535048c4472a6bc06bc07c59ec01084081062e4c067849b1d254c68106884186301ca41af106ae81afb06bcc1a20065ec1862068bc180a001ba5cb9da4b041abe18186d0638c197706398572706bbc1af906bc41979065a81ab5931a60b043b6dca0172b931a040721063a818e90638001fe23a474 (cond (Nat.blt j 25) 0x106ed41be806ecc1beb06fb01bb0101bb6013628533534299941bb210f066b819360649c1bb90658c1be406d969d758ec106f981be906fa81baeb8d953a041bb3001b3706cd419660072e200875260418ef062e4d8c01d4c841859532a0419e24e706cd0193f06cd41bf606cc81b3106cdcaf81b3806cb0cd0006fcc19ad06fb0e06a94906db4b95df01b6b77a06da99f08062cc2a909c18e2260332066b9c8d5f418ff06e80b62006fd402a580c163c06ed01bb006ea418ad181b650087324061ee8ca8187eda3a068cb586c100ad81bad0139cac17d0186a6e60678c9ad8d97c17e5cb1c90006ce01b3c06cf824e6060b57d57cc186906e9c19e226a06b902b8193d72606cd81831064d80062a8284ff818b92372b37b406d9419a5064f019e506de772e982415f606fac1941ba72fe06bf5bf09dc025485c106fbc1a402550801001a3b7a7069dc19e22b82ea13806ba9d8c1bed19de41be8067d41ba806e9019f6a42d61b05be1fde1ee90a81065901b37da4310905ca50c681001b3f06bc8000feda3041aa326a06ee81bb85270a10f50f61f92c1a34069c9e80db41a70066ecac4197d06dc419be29ce89181a2906cf41aec1fe074631a40b07e98c4241 0x41ba6ea9fd6b043f2dd601cbfea8a040068d429019ae067b019af06fdc1a6906dbc1a6f069b400a506ba9806e941ba906eacb1e206de01a6e069b01b6e0ba9428049066a41c3b06df8025d080106e8419e057e0c1b7e068c41a2206db76a4c42410ba0bb011e81b723c193c06ac01b7006db81b6c06894dc03d01bbf11107091006fbc1b78476ecaf65b04a74ca53a04006fa02b4a06fa41b75473feca65904720006ea83c818fe4732af4a02f3637063f01b75070c01b7306898ad819b934adc1b6d2b806dc80065e41b6f30206ea43c418fd47247f2f263606dd01b720689419b82b606db0adc1b71001c3106dd01ba907d63d066dc0321d8c10e347206dabb1ff5ac10ec742805d3298e8106db01b6ddca96590772a50e4106efa16ea5281064b81aa206d881b6006cf8d9b2a7596c10e5d6531090400709419b606ec8206da819fe56b06db0006df439418f12a82e643f001b7b2f37aa0a006de5ea01a6077106d9c1b78061e019ab56923b098acb95bec1a622a70b962506d801bea76106ef4186f06fb0196c06ef80063802dd0d018ef33f730281b732e9181bb0065a01b3f06fa4306da41be206efa5d3586c10c05a8064a81bab001b6743e13fb658241))) (cond (Nat.blt j 29) (cond (Nat.blt j 27) 0x4183406dc818354b200b643505606bf4b070dc36dd0a011c5a83071e86c836e58e01628001c2032b065d13a4d981be106ca8014c40410903cc941aad2bf0189419e13354aaf65421904006fec182a005432404182706bf01c3006fdc19ac071a41c3106bec1c6c06be01abd062b95ecc842e994e012c1c6f62133103f698c2410e10e206a99db97fc187b74db63a0418740db9648040361d8c1071b658ae82c1ed7fa6b043b5d0a01081bf1060801bef7fe06fb9ca81aef06bc8006fc44e52e836e5d20106ec5fdcbd81a6c1392b10db654804006fc41ba10b70b8069f1d901872061ac0071a02cc19e6062b41b38071bc5ac1c201a90a0071e1b06b9cfb0183342006c8dbb0d90ef01930129486067f01a6e0bd0b206ec019e75ab067a0206ed81bb506ecc7f01ba806aa01aa6001af2a7592c1879432a07590c424106f842b40067b81c673b5071941aa2063d4f902d484201069b81a6f06dff2df592c1b7c964a041b78069e990b4c6c13003261981b7ca64a041b3d06d881b3e33f06ea81babca9fd6b04183aff2a2813c3fadd601dc9421906dfb25281009070e81c3b3a922b22a069d818e906caea1f592c1069881b7300b7644041a6ffd6421906a1fb5ac1 (cond (Nat.blt j 28) 0x1081ca506fac1bed06ba01bef06fc8516101106fd01bf506fd81bf7001808c9c801ca1501bf60749c0350c4c1504f802a50cc176f21deddf4e06ce01b35450b8087a432a041c6d06fa41c7a06f9c1be5071fc9071f41c6a17406f883f6a6201021e58ca8106b071b00073b818ad063f5206bd5dd4e06da6e5b692c1071b0187406cc41b6f063b4377f701cfe429631a0405489dbd41beb0c1c68879642a041c65071d41c7200025c84c1729641a06e4b4c6c185cb92a041c68073ac1b2606abddac1c2a641a30b0650a8c6c13fd073d2e534c6c1021ee58a8185b962a041c3c071888073945b81aa9b75da4b0400708c1b78542931b055098c6c100874240436995201070d8e1c1b3472b961a0459d2d9e83b68c4241542a31b041c61b7da54a055ddee259294ec10018fb060e81b3db96da3b06e5b54ec11ed6bb6f006ec40354c8c1b95d31b04193d069edcb81ab0729651a059468c2c1002e58c6011c1b26060c8000a763305bec2e98c60187a632a0509d8c6810618daf41c2306889ca58c6811663703aa071ecb9dc950f44ac07f706690018c40c1a96310904018c4141171681ca2062cc1ab206bc819feedbfdab058c6e82c106db41ca4072897c41b74 0x1065075b83b1d4a010ba7528056cb69d50e41001cb75af06dfa5d7592c10040650047b2072e41abf623068a41c334f4222070d01c366b8dcb7649041ae80ecb728046a01c37067fc0070b818fc7b606af01b631c5070c41c336b527b070d41b6f06b9a59690ec11ec06df02e594a0106df41b26652a40b04fe4017ea590e417b46e5063e01e4006ae002590d815f95ba00a6431050f01bb57b11a50696e2001d3f06be4197d067f81d3806ce94074d4036ea5c1065981cbe06d941ab10b5060fc1839070a5e9435d8c6010db9728041c25060ac18e592e8ec100b963307fb6d8e41064dca081984072b01a4018575cb64a04192d064f81baf0658c1cac06fa800db6428041c2806fd81bf51ad0190ae86c142f75db64a0419320bb0ed7528041ca0074b41caa0002e99081072b50a9eadd7299281072a81aee064d41b6b074a8193a064901ca785c742a040069a90c018a7062a53071066fffb658e413c1c7e212b81ba006e841ca70e87428041bf300a7433045e41cac0818bd72a77a48076f069f01bef073901c210c2e990a017a3067c01ae7067bc1d23071cc1ca00369908241140072881b20141a7806fa81beb06f9c1c72073803a08420106ff003a1c901)) (cond (Nat.blt j 30) 0x419e2121070b979118ca8018f806ee039bfb6e564173e5bdfa9530907ea594e41075800076bc1af60db9628041daf074e01c6507f062e41d640a0129165063cc18ba064d45074fe596e8ec10c96548043fc1c7665ba31a043d40531ba0b07e94c424100fa65507b6fe96c113974db53a044e404b90b50ff26506c80206c89fd419b20f9063a419b3062c01da4074b804717bd067bc19f0074cc1db1063a29d354ec1074d01db2c97ed5b041dab072901d67017b81ba70699c1d22074941ba806bf01a2e074f01b01ae7083d82c41bfb2617f1069a01afe0372a58e414b1073b17f47073ec2dc842014721b20be00b76240402dd090175b962a041d7d075fc19bf071a81e8c4fbcb7d32b05a7b8071b0752c13d63b073c40872931b04380c075e93a41ce8075e53a81d7c073e84d819bc0719c1c68077253e0363952a071a81c6bdc87649041ca8193e01ca1001ced1321f592c106cd04db29bb4ec1071cc007292d721ca81071f0a4f3135da87439053d003634efa96ed3b066174cac17ac001b206be3002a590c106e901cf34707f106fac1cf122c0df8c1bed06cd4196b075c6172dca81073b407207ba06906b9c1c3a2065b9072c42ad8cffb298e41073ac1a7a (cond (Nat.blt j 31) 0x5cad8c681b64da3b05a8f2db68ec10cb642804009da41da72a00769418e607690ab418f32ae140069944fc1ba507681d4a4c6c106f984fd7901d612ab2ac72b941a072e768ec11643366ba941a30b05ae000768818287a4075fccb4383ea4c42415ab74b931a05dbc1c3f001df5063c41d7f0d87428041d7b001df0201df3068941d7d0689a58ae86c1063f41d7996ba31a0438435d84201075d89c96901c72072e9da419f085c964a0421504201547631a041d33133069ddf004eee5b4c6c17f5073ac006b8c1a65064bc1a019f806da0183b00ad85903077b81dec063d10cc1d72931a30b04bfc3069b81ae106fa56d801bd7fc742931b041abf000258c401074ec024c85417f4065dcc8c1901d294250076546041c7d074c818e0061d449c4a15e81cb5074f41b76734173074901a6c23d074fdf0650096431041d2f3c183200da653040369954106cf01b3d076fc1cb0a96d53b0421390758dfcc1ab7001b396c9f81ab60d3c01de7075b01da3060f01ce0484c01cbca65d31b041cbc017b04936a594e41075a81d6b075b01d6ffd531090403b59541a96fd5b044074a81cffecafd5b07b3ea5e811ae1b6001bb9076071b41d680019e1065c4182b7be060b85 0x107866369b071841daa060181cfa7c1dfb069e217190a810002dd89c13240edb62805a881d01c3e4949d0c681077d800659c032e59010768c1cd3071001aa2077e81ca1075941d6309bcc4e0196b7fc069c8196c025ad8c68113e160622163069d81d3516600c8752041aa3069f805612a117b87b632a041d62075801d3e5419ff0096211045069f01df413c2a5feda329041d330c1e04e5d7258a81075941a79160069f801a80c19627f3069a41963001e66068941ec69dba7ea5886417b06e7077b8b9c028c40c185b642a06192e8ec1073801883a190a010c8642804c958af23b6da810fe8758041d7087cb92a061f190a81dcbfa9b0719368ec1e8fdc6a0402b3068b01d2f062cc1d2d074ac01d90981067ac2076d05f81dbe077801de17a2078dc5e01b0006436f0627c19f54c1aba075f11e018e90054211045ec192962006afd9998bea594864130b17e370060f98a05fc1d340649e5468c2c110b8add354ec117e20193596a531a04000b972204afdcae54681cb9d53b0772e54e4100d531304bd40063c912b92ba018ae4c6942c12aa336063c1890add8cc7a953109048076e032d94a01b65da3b0401d89b6e4c42412a55bf063ac4901d662b25ee5eb)))) (cond (Nat.blt j 37) (cond (Nat.blt j 34) (cond (Nat.blt j 33) 0x107b8aa5b68ec106f88ac01cb2a96d63b041dab0fca96d31b05dc5fe018e9076e02dd842010c76108041a6a00ed4350403b58d4116216706ee035e707af81c780789c1dac079e818f207adc1db7066fc1da91e2076cc1da7078c599d9a01db1060b41e2c06c94d068ec1d33078eb6a5c86410798818fc0fa078c44a03947e43981df90e7001afa00b962204b07691991995dcc182a078a45666078909d58d42dd04201874931b041e200718dbfc1df77790e20e3077d47d41b396e0065a03c43d81e60079903dc03f595410f92ae2a72af001cb2181dfe073d81c6174b631a042df2e7b4ec10ecb628041df262b672077c07c01b346bb0ec0f1078ec1e3f0f2b6ca53a043d000758c1e30064b81eab62947c005a01c77c76ed4b041c6f12d00cb752058981dbb079ac0070886d01ea9063d41ea70cb8658041ab106985fd418fb072a01b01d22075818ec1d3e072a41c6b078fd80087625041dff068d9307a881a62069842dc1aa4725724241d75075de1db692c13be72a075e003b69141931a40b0658a906c11ab96a431a041ae5072f01b3d0719edd750ec1cb9d43b04ca8cac062506ce45942e858818f5081e232fc65a6c30018fb7e407d00778307707907a 0x10fe7a00ff120009e8018c854106007a817e01aaf2a7068fc196e060cc19393819f00718cb281c7a07c84196d07bfc1aba1c036e8cc10689801d8c901060981aae079ec19ad0b6061941d7c062982dc1d7f071b1b941d7884b632a06d8b686c10f984cb62a040260eda3219041860876a32b041aa8001ceb06fdc192406a9c03b4079d01e62079cc1ca6078ec1ee500ecb95041d76075cdd88196206edc7c41c6f077884d01eb74c1ee6064c01ee9262974d32b041b7e06fa56f8062206fb47801ef9072cc1ef2181eef07bc01b21fedba29041e78071ac7824cae82c1876ba2b04192c06a801e6d0fbc87db6b041d7007af8e064e41db50a3008e6e5b58ec1069b88e41a6c1e9063e81929069f41a63079a8197c0f87548041aad141e655bd87ba62a042ac18ee00a62130420719018f1076dc607ab01de6077a480018ef065841de53ab220075bd6e40081db5071881935063b81af3075981de4069ac1d691fd53c1ff007ce1ff69a8107aa01de5101921077888cc3e298b4c6c106dbe12e98a815ae070b41eb33a1064b01eb5079b80301dbe07a9a13258a8107acc023400a7637041875063e43e0186362d0096314041e2966d0f3070dc3c98076a81dab) (cond (Nat.blt j 35) 0x1065854fc1c74723141ef4081d41c41ef3061899ec1efc073e019e21c19ad001f2707a9c700764200432990a0153407ae818a007ae01be5001878067bc1c41cb50ba8548056001ee208b8cb9488c1f7732e06691bb802e707c841f7007b802ea10a01183b210a010c1eb207ad01a68b8ca64a041cea013e721358ec1073c41ce8001e776e550cc01eae073c2a1358ec107398007d901d65062cdf9018a9077801e24065ec1c6c07dbf71d0864100c754504407af41ebb060a41c717e35f2fb65681569954d63b041eb0072c80c8ed94a041f2207ca01f27079ee50b586c132e001ced061d54a01877547210a042983294b1ae14ba61358ac177a0050ec85480721758ec185ca63a041e7e07a8006b40799aa1758ec1a97fd6b041e7b001e320fecb48072d358ec1b4c972a041ca106df0007bc72fb6968107aa032d50a01078b552e9ce81070e8000a9623041ae9077f43072901c2ada97629041ab9001df23a83c1f29281f27068bc1876077e41ae2065f01df7061ac427a73707090a89190380fd90e818b0063d41da206b8de9258b686c17edb5d963a041c347a77a60018e22a0060b48527631a041ea406ad01ea30bc00854240418ab06af9ec1fa616d8ca81 (cond (Nat.blt j 36) 0x15c1fea429751a05d6e98681063f81ced0af06bf4006f901be574da63a041af907ed4035d514106be81b6900db7560436d50a01001a223ff06efc1be042006f843b25d60107ec01ee406f87b27e9ac1077881ee142c961a041be43ad0edc42807b1fe9ac1c4db63a0403b1d1010ec43280400cb853805fdc1f230708c02614c41fecb769041f7006e941877076c81db1141cf907e881efc076a42067d8fcc1e273f407adc1eb9001ebc94ba63a041f3d079981ba1538c8db94a04fcc006aac1824ecbfa9b041dff00fa975052d1ecc1ef6076901da3fa742190418e652f0798400a2301bea073ec907da3fb2e9241068c3fb2e8e4107adc1e7006a9819ec079b81ba906ce41abf0c97528041baa062981ec1bab07bf81efd2f56a5859742a04207bd41b79077ec1eab07bfc1ead07c84fa09859fc1f250216e8ca8107a12f092c52c8ae41dc06a92662e506f801f2207dd81aa226e268078cc1bac001f7f7e507e9402ea14817eb7ec6f5067b1ca419e507585a632a041ef600a881f3806e0669c1f7c7e206c981fa2071d9fa81cc1ef567d2b46a5001d356e407dd81d2556507e841e6106ef81b41bbf066981bbc07dd42e1d4e0107b81b8818ac6f106c901e63 0x42820078cc1c2806c981abd066a81ff5c8ed75a040071a036e5d601cb9ea6b0419a8065901d6e03fb29da4100feca507faa5da410a807fec196a07c3763774ea181f7c06eace8c1ba906ccc1b210678419e9081fb04660709919c1a41f2c06a07ca81ea0079e81e7d00207ef41cc1fe20719019eb07ec41fb2075d419a107fa81d2d6ac079f16b95a800a0801f3f0a099cf81fb0061b54d0193977784b732a041f62cb7d63b041f3f01207b8c1c60071841fab07ee41ee607cac1ffd0618c2823061a4186a061b01b39061bc2e550a010ba54280420748d7d01f6b071a819345a507cf81f3c0255298ec11d75e100dcb5504407ce41f3b0bf54ca63a07b3ea56812401315358ec1147010ac192c07cd81f340718695358ec10b9731807b3f69681731a60b043b150a0154ca73a040075819ddb1c1fec07fc81838060e41b28763068e8a8c1bfb068cda881e3207ad41dfc07eb8e8b2df586c1765063981fef5e447606ca59e83b2d0a0142b710a050ae5c681971a60b04063fb2e824107e98180cf41eb007ab9fb8cf824f4062941831060c81ced06c841922060fc2cc0074b81fb707090a06bf01ef253a07cd01f73073b01dbf54ba63a04406fc91b94fc1de8))) (cond (Nat.blt j 40) (cond (Nat.blt j 38) 0x43b6d4a0166813d075ded5358ec1001caf3c286a00dca77059a01fb9122079981dff7aa0a0a81cba001fe506fd02d0842014e93eb06fc6125d4a8106e8802d0c90106de41b670f4271068bdae5c081fa60c07b00a1881df1072a8907eb449598c0068947062c81ca65f3141d3707ab42868061fc28240a0a01fa64ed0a0bc1dae0a0c6e1758ac14ee365d681b85d63b041fbc6ee63f0678c1db731dfc7078b4007fc81a2c0a0ac19e2141ebd0a0b419e15ab07eef2365d68107ff9bb18f41fff0a08c1db529df45078ac00a1995bd2281db407288036a5cc163b101fef5a6068a42828079e419bf0085324042829066f41fb707fec70a08254b586c1001d2d0a0f8187507fe81ffea75d62b041ca97772c1cb25a607dcc0372e1c1954d61b043b323b656810a08c06e2071981e7d061c01ff5cbad62b042e88420106a9c5b85da2b06e369d68107eb1d4a986c1002079e02827075e41b68067e81b71067f0007f815dc19fa07fe41d78066c01eab075b83001e7906bf81c34576067e41b26066bc1eaac8db95a040632a21b041fbaea63109053811bc1ef1070bc1e7e470075fc282606d9419fe06bf01a7d0a0901f690708c1b21754da2b041bbe3b13b30c1c2f (cond (Nat.blt j 39) 0x41b31067c81dbd1a30f3018f81beb4bb63700ba754041ffe0b90749c1dbb0a088388282c1a007a906841e7d0f11a26d3ac394043306fb81860074a41bec00da753041cf70a1bc28734b807ff189028630788c3c14cb586c1573742d61b051e6a5354ec1075eaa759528107ac90b327b5d281ed7f65b040735141fbc06f881fba07ee01ffa620076c83a03ac1cb8072e5d801ef0074a860a1a0406f98a250a428a073d070d7276952810db7548041ead0e80fc0e70a2bc007f8c5d58d18d404be075dc1c3906acc1ef007bb428a800a7603041eb40a1ec1eb50a18c1cbb06ef01cf6101ea30c0261504147f07af13ac18f8001dab07fc8907ff0006ef81fbc542a61b041cf807c841d630c1f260a1b4ff988438028a8b9da74a0454fc7330a1c00531760b04029d4cc106ec81b760a292e7695281001fb7628629b9da75a045a01eb4169529731a042ac0068f2610c4241079e830a1f5698286a07f901e710698028274af07af828790a90a1b4283506ea81bae0a1f90a5cc6810018e10638c18e4072d41bc1bb107a241de9720101e6f00b854504021508810019b0077842822078941db04aa0758c28304f6932a60b041fb1065a81fea1f506052b931a04196b5fe 0x14a3067ac9d028694a5066e01fe707fac00a3a0282d068dd313f06ab828610758458018fa06c9854219041ce40a18819b607bc41ef007ff07779601e6107989ba81ca30a3ac283b07ba060c28b10a3c18ac287e162c8eb94a041fa6019dae1358ec1b87d64b041fa31a5077ac0074a41f52c41fa21a4077a80661074a81e3c00feda504ac94d63b041a32068d01b370c1e6007b802833076d97c428b9fea6109041cf45f4071e42f800c28ea13707cb81f2b0a2e81c7952bb8da94a040101db307ca41c77b87da4b06e369d28107cd55ac19bb0a39000a1bc283d07de01f34072cd99019ba073b828e356a0030a2841f24001981f76071909064a4192a064ac192c073f41bf9064bc38838c6073fc1e310c03698c810a1fc1f22001ffb0dad2a5d08641066d59dc1f2f06fa94941a6d07cac1e2f073a5dc01e300788199019b3073b02833078e88f948800778428284c28320f7067f41b13c41f2006b53d06a01d8c1b4036a5c41078adacc1cfa073ed1fc1fa007cb01db80638019b26b0678076fc1eeb17216d079a82875074943981fed0678068f69cc82410028bb5e40a2a0c078a01e290a2ac1cf7073e41f7e07f8c407fc41eb30a19c20a1e028b707ff82825)) (cond (Nat.blt j 41) 0x41bad078ec021d90c107e9c707fe01d360a4b41c6c1af074e0292b06ffc1a7a311b81ba0065fc1d7212c22a071c1ccc1fa30a2ac8808a549d90681fa97639041c3106ac9dc028af0a1a419e00679819e8642a30b06d7699281064883801f2952b961a041c6a63a001b73077a01e7f07a802922075b87f81b3706cf01cb647d0974208041e7d1a90a4b81c663a00a2901d712220659028ee3bc00d632704ef11c42866076b95098c2c1060fae7595281001d2b074b028fd0a29c1c28070a51e01c62001dfc47a9863109051e91ed7b42ecd0a2cc0298c4c10fa56756807fa81d28569079e028ff070f81d2a06fd5193fb6902410a3f02861070fc1cfb279069ac1cb7cb7ea6b052a41feb7234ab064ac7c06078a8197c754da3b041f7200ed754041d600ed5428041d240a3d428f607ca11dd536d8e8100462c0748828f00a3cc286a0a3d01f260ed8428051d01cfa84db63a051d01cfb07ed01cf1073b80074e83d01f6b069f019ba072bc02c28f407a8c1d3b074f42ef6a5d82410670a3c85fc1a2a07f85bd01ec2e150a010b853180402190d4107098183f0e61758ec167e061a8307fd400a2d828345686bf074e41fe96bd07fd32d7592c1b5c864a06d725d281 (cond (Nat.blt j 42) 0x1073f41b7707ec41cf30a38c1f790a5812ed1d49854a58c68107aed4ccfe879819b794a631a041dae0a5b81f7807e8832e506016eb07dfc1db8061d578dbd0187c0a28c18128c006bd41b792828e0073bd7941ced0fe071fc1c6518dbc20a0b01d6a1029610728019b307698580293f069a019b907edc1e39073e88d97f81b6c07ab8006eb01e2107ae41da706dc09a4dbc28bc076f09f69d74cac106de400759c1d68071f429390699428e3976ba3b040065b01bba854932b041a6226400a932304293acba3209042937070fc028196807007cec28ef18296300b9876059ac1ef6081eb006e8c1d600758561b907588293207fbc1d630759028bc07d8c1c3d0a09c8cc28250a2d5088183d0a2f908d0a90901d68002821075fc1b660a0912b018e40c28b4076b48c828ab1b800da643041da007da801b70a2ec1da00a29c00669419a6075e04c819ab081ffe075f01b630a0852a48bc18e10a4f028b10a2e81b680769c28a607eb418b207da13c1c90282e2a73bc4f2001eab0a4c81b7e0a4c01fa8073ac89c20a2a41cec074b428b707cf81ab907ebc1c380a0892a028200a2ccfd419b00019f646e0a2bc8b61da50ec1070d81eb30a2d01aa2067ac50002195181 0x100000003c1000001f0400000bc1000003f04000017c1000007f04000027c100000af04000033c10098763040261d941008765004000013c104321080400001bc100a98660772ea5a4100000bf0402a5d84100dcba3040372e941dcba869043aea62010ba9828042ea60e010ba9848042ea6160100ba9820772e9da410ba87580772a1da4100ca980043b7262016300032100049901c68076a419bb0a2b85982863065265152e01bb24b90728c186b))))))

theorem ok : empty (outer blk 43 700 44 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 43 700 44 CC8.ok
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
        exists_eq_left, v564, v3567]
      cases h 2 3 4 <;> cases h 13 14 15 <;> decide
    · revert x12
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v564]
      cases h 2 3 4 <;> decide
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
