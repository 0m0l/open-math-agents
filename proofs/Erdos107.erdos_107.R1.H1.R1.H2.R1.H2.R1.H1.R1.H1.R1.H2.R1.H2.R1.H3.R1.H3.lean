import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1

-- Step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3: part 3 of the decision list in reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1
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
  [[(1656,false)],[(1929,false)],[(1383,true)],[(2202,true)],[(3294,false),(2748,false)],[(3294,true)],[(18,false),(3021,false)],[(18,true)],[(1690,false),(2236,false)],[(1690,false)],[(1400,true)],[(564,false),(3567,false)],[(564,false)],[(855,true)]]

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
  (cond (Nat.blt j 9) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x4a472f6a5e81dcb9769065d6992c10b9753804000dca61042c32df69ac10edc818042c42c832dd4e0181ca60a05d6ea52810b500a640106a50c824106074187257692c182c951a0450cb9538054ca506c1db94109042b41a02ac0b95da4b06546e82c10650a80206590281531640b0402a590c1eda96490432594e01dcba649043f6a6201c96da4b042e994e01fda650905946902c1075241e403c29b72595241eda6549041c81d41da0b19468182c961a07197692c1961a40b07fb6902410019bb6994241069cb9da6b041ac32e50e01b9da54a04c0600002a594c1078dcba659041e02e990e0103b6990241062065066141c41c2592942c182c641a04dc6da54a040203b6e6201fedba590418ffb6d964196ba54a0436d90e011d906e82c102e5b696c1db9640907fb694241829641a05906942c1003b6a620187eda6a076a5502412e0a5506811e9d50424165432090421d50e01001d950e010ba65480432595201a543209076994424100a65130772584241c87da6b07b6944241432961b043b720a010fedc8807276952810db943807fb6e824182c941a06506e82c1002e594e0175b964a054c9906c1a9641090400b96548042e590e01a965109050c9946c1 0x42e43e03e450bd0bc13b69042410f400a6411043ac5b03a400b70bc0b8002e859848459000651351387470c5b83d85bc913c13f16028b0fa0064105044a43f0c0fd0ec12834007516a135006510504e0ee13813b00020840817d62c4c04cd8e54320904207124b0059c3bc5a369b952c11340a713713800cb822060ad946810f00b481c640a0725b552c10f20e10fd961a50b04006806913e1290e312d1300048c49048819848400700e800dba630402a580c1741a60b05d52982c1064431960b060a5d06810fd2c60fcc9d654a06506982c11a5e99528112b06b126003cc3d0e1240610ba9438041843d03d43d83e03df550c8241a9d654a06a5b552c1ca9d54b043acd402dd80fa0eded6510907f59442410ca6548051412001d950201087540806065502813c39c3a36a584241da965490533d40f1dca954906a57592c10eca98807590c8241082f83f41d01e81dc0da6410904ffd64109042a832990e01ecafd6b072ebb5ac10fecb88040075819650a060a5946810675803b69941eda61090428c02a584c1067532961b042c02ea54e01ed6410907b6a55241c95d64b047dcba60905d46982c1951a60b060a5d46815080bdc8da97a04075ba64a0656e99281) (cond (Nat.blt j 3) 0x10a416a1270a51a613003fb6a5a414571370c97538044e04b84e87ba990c824113b17a17b0a713f13e1c2a45985b436594e0116816efa65109045d7b67e9ac1975da4b045a03b65ca0106600029900c1dcba409045be5d6e92c11390cb9728045f4782592e82c10601a1fa64109045ffb6fe9ac1003cbfb6992410f20fd0f300025d5041382e5d0e010c97438043f725f69ac1383b05954ca986c113813116d16b0f8e6432090436dd4e0135b4c6c05c3fb6dda41003bb72e9864113007f0a0531a60b044b039018c2b43a254a986c10ed2c2e550601329541a072e7596c10fcb9880432e4ca01cbafe6b0431ae4f697992c13c71a416454032e7594e811a21624c00bf12523fb69524144f160062319640a06e7694e81729641a0432e4c6010ba972804390394398017a0fed9880723594e81c8d952a0723694e81d95e64b04e17edafe65a07f990424103fb590241fedba69044c2e57592c10e672b951a042dc3b6dca010b8b75d64b042d82f02d00304f43d04f82884f0f13b0c2ac3b9d782b03ac28d4c6582c10ad1340a60b40a70750ac0ae0a91690e00040a20fb0a30ef0a4e6531090439c2936a7996c11220ac002cc5882d05945982da0b2986810b716b 0x44a04a40b75da4b06d97692c112672b651a040176263a9654090499c5b01d01d523a1fb6da810c1848d6e5b692c12360f1238021f2e5a81276cb9d54b049d05267233432a51b06506942c1b7da43a041cc3ec0b7da54a06db6952810f872b641a040edbfa9b07fb6e5a41a96f54b049a801fe87db96a047f898002e594c13c7fc7f8380880884023b0e3070237ed965490448c8bc4840060006531504c9d94681266729651a042e594601329651a042e9cca010b9eda9769046d8a1b81eb148c88b83ef69bf96c11bcfe54109041d95060103fb69964107b1e006607a071b97da6b047b3fb6e92411ec06e97ba54a047f488801691ac1e10fb431a60b05cc6982c197a643a05ca99468113d0b97318045b41f81fc28028803b594c100fe65507f94c4241da7e53b072369ca811ff0b0fed6549046f87cee7690e81f54320907b6bd52c1002f8c1ed1ec1f20e12261f11f51f80f6da9e54b0481ef0da6548044e04c03b03c43e7235952811f70a81b7b9d654a046a9cae5068113e0a9061b7d654a043b832dd060113b007ace1ec1ee1a51ef1f21a61a71b21f565946e82c10db654804000a7541046fc1858147ba1ffb5a81075c87d96b047a03b7b6584241074126)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x4021cc9810872108041ac03b6e9412bd2be2b01f82ee22b1ec22c24bc003fb7101123cbfedaa043fb2a20116700fcb84048d43f20ca0123613708af47d0af967c7e07e45c4bd02d85d07b002bf1e83079cbe47a472f7170dcb9659042d002caf47987943b7594c42411e61e7da9f54b047c880b02f50b4109fc7d4036990c1169185aea5f552c113013122d69b71d0088c9989ec2f49e42fc2b8a169a7d643a065e994e81ed6f54b042f47cc8a5700ae0780784ad47887c87c47cc02b01e72b12af3cadce00a7641048f481ea2761ee1879c7a47acb98c9d9068172a641a044fc2a43b69ca01160a7d653a04d1ba1bb0f23c7ad10051301c88f72a5da412201e3384c87947a8b802e84d801e1a75d64b04025d50c100da975042a5d4e01008d07808dcae8007907b07d1360ba932807f6a5da41da9754906a7594e811f70e50af1f5c97ed6b043b2e62010fec98807b2ff6ac103b6a1da4100da980044ec3208420100c8424040320c90106a23900a965504abc8dc1acac002a591c10660740ee1ee0ed1f00cb74380432dcca013c01d950810b00e8fa96549043f4307272596e92c17c0348eb6e5952413f72e55241144d48a14ca906c1951a40b06df694e81 0x57006510304e91eda9520904e8210e54ac10cb84380427829429ca90aa0a98ad03a801c3f803b2e9412b90e8fed6109072eb596c12694b586c12a0ee94a8100ba852a20e32b42ad7e0ee5ca8183ba92a041bb72a48641007dae359528183b952a043b6e0e01001d9442010076514040148408100762100401948541da96219050dd94a810096520041ec2ea54a0100da955076a544241da54329041a41cc842010832108060e594a81dca965906a5b596c1fda965907fb65964120abc1f86ca0ee58a8100cb832043b2e0e010bc4d457b5bf56c15bf550ca41501f82ea5ce01002d83d42e02dd8839642a04019085c12802ea5c01db97219042a43342c4b83c972a04037fb590641a74d62b06a5f592c1839742a0401780cb973804025c84c11c3fb20e01c8ed97a0721fb5ac1973d62b07fb588641020f258a8183ca92a04ba92d51b04b0089cbaffb550e41cbaed5b040d54321907d50c8641332432951b048847f8cb432590e017062b765d07806207a079077c96ed5b045b7fb544241b97d54b06993546c11611a1003a439c1b868aa7590e8161c1671682640710720730740261d84241432761b042e9d0e011bc0083101040210404100832050402108141) (cond (Nat.blt j 7) 0x4dec036a51410edb73804873ba42a042e290b586c1005a8d421eea4a8187eda2a05314ab1a372604b01f4dd14e484281539610a06a4b586c10b1021ee98a813b900da621053126010986d401d95101008754405513f09721080401c84101008742404021d490100752030401d9088100765220401d484c10097521041ef6a590a41da96529041842b4e0096540050bc18ccfda95290419c617917b17a143d81bc29884201536210a041bb72e98a413a500cc45d0fd08ddc0717c1800366dcb962904d9d506f7800a3da9651904025950814250ba9548042a81b021d44201432510b04029d44c100a75150421cc8201dcba51904029c8441dcba219061dae8ac10762108041f210e58ac1066205902accdb72e58641337009751305edcb9519042acc732961b05d0e58ac107e201b85da95219040441f01f4a2f954ef01d484201435210a076994c241fda65290421d0c20113a749653a044e02ea5d201135da97529047dc00b12aa5758ac1a65d62b04180254842013b006122e65d4a986c15c21d48201514a98428100014c844113fb5946412b200da65304abcea4ec489cbb402e53a8da6521907f6994641739652a044a01c049f6a5d46411241e70001484001 (cond (Nat.blt j 8) 0x4dd9d43100fed3a7f6a586411a81fb22b42542f00dcb7505ac75d64b04fc43b1d4e01ecfda7a040061ca9d65b04206f4e24ac1a2224005b45ba0ee98a810cb8308045cc5d00210c081839210a042222061068069005d03d469842fefda954907fb65524122a1a21a100ed984a3006540305806d33fda9f65b044a889c1e9400fb4c842bd0c0e80f9c02a588c10ac42c1a0cbad62b0483f4324cb9d62b04fd42e48420158cbc5a83accb43885c9c1100ee3b40b95438051e9ef654329042d44f5117a12d1781641651771802cf88188184f841c47c82d04f04881981c8fd84a32fb69e81163007ec032ea5c1fecba690530ac0075217043dc3f4c64c9c38c598025c8441324972d61b042e1906b1683ef22174ba92a05107421080430ba951804ee185dc0aa00036a54c11e50875428051b3d95086413bb67d96c112d16816e1670002a5d5c1a97d65b04912a28ca5d46814661e5754a61b046f479c015040813ae47a01d6990681138cbad64b0451bc0e1a75d62b046e60e5d4a8143f12265432190400ba9718042ac4b8025d44410a100cb97404edc31b21ce8c1d54ca582c1010e17543962b042901b550d842c1a95d61b042f80754ba2b046acec8bd415084201 0x1a65d41b041f46ed917700b87fb2992410bafda65490432994e01f6532190404772ba2214ac4ae2b72b03e922446dda95419076a550a412ea46d12300b9532076a5086410ecb538061da50ac11701eb11381e4bd46f7ff590ca41879642a04926b3bf0060087322047d60ed50a810a25b729886411ad7299281064009907ac997590c86414ed062094f4ee14ed20018d185ce590a81325410a044fc046c1390690096530043e4025d51c112f1bc539620a043a9481d5258ac10ee5d180a8c7a891e2467535434466dca9619041b4581b0064103050da16e5928163fb298641085410805575ca64a0769d5064106a06b0078069b72e592411381a649d0a586c142e420edd0a8124dd4032e98c1432fd6421906dfb59281cb9d64b043add4e0183b942a051b650a986c10018d0ff72988241468b7ca64a040171429cb7ed6b072a7b5ac146443ada64219054e590a81da9641904f4fa536410a049a46989a078079879f25bb52c1a92d41b07fb50424100bbc4e82cc1811c83b45e8780480036988c116484ba62a0421084201410943c802a5d401953d62b042900365d5414b91c5ec5f1cee98a813c2a468868c5fed64290469ff6a59241fed9649048ec6cc6c8022d)))) (cond (Nat.blt j 13) (cond (Nat.blt j 11) (cond (Nat.blt j 10) 0x49a88987f87f48848900a8d654a04c90d1ec1ff1e6222001d81dcbc09dc3e41e0bc76d4c8641db4321904ba03f2d4e010fcb438050a4456057553d574096c05cc74b72118c9f8ea08bcbfc7ac7a003280b83302fb590ca4146127c43f0a90035af5ad4e33260b6da7542904cb50fc9e8280016e2b5cbd654a056b52d8bd3b59486412770ea3590e815e41bc5ae2271e01e300036591c1ed6421907650c86410a04ad1bf1bc2e8006812e4723900765120401950541239528751a0421d50601239008752604988aec984bf000065311076a58c6410bd27a079da9530904c4ad57a179da65409055188428113bd654329043f88c88e83dc24b70c02fa2614ec3fc4ee2291301bd1e51e01bc1e300becbe89c8be327b5968123e3ba83c952a048f25ee996811b9cb9ed6b0432e5d2011ba1b61bd00029d50c1a75432904b9402a551c100543020561f34ab0a44e84beda6430904b22e144e4010840811375869c25504201754a21b040a7542190540a0839542a0552340e01a40a12ea1ff2e926122e2670bb0a3a62d41b07fb5086410a3a65d42b041fd3d000084321040214c84127a2210a30852108049e81e032e22e03a32be2b73f022b2585733ee4ec4f007c1ba 0x10cb971804bd0cec7b8bb25ce98ac12b65b02e80edc83806e4b586c183cb92a040659a13c01dd6b09efb6988641ed96219049e82ea10e01218ec8cfb699464100da655050ccdccbb10b509d9468163ffe54329065ca946c16ccb08d97e54b0404b25f6578842a61b04a957d20ca586c10087426047c0bc9636b0a6972a61b051930f65ca810fc84280765f996c13bf994864100036a594146c5b5eda96590508bb6a58641eda9629043fb70e016301e84b62720ba97580498c9a086222211ec26f23826c4e9eda95190614a586c1e654329047942888d8cf0fdff994424136dc87fe6b050d03f210e0100dd43f55987a95907c958c4dfb6a486412bd0c3210807b6990a4185ba92a04a982ed4752961b070f5d4a8113f9908641cb7fe6b051f15c15980da9e64b075d7992c156fcbfed7a055b0032c5e85e95bb00da963041ad7e8cb10b83fb6a2010feda7804cac03fb69010fedb88043fb6d2010fedb5807721d8641dc8762904c991b03f2e0e010fcb848043faa6201db84329048854dc02ea0c8100ba84207aa5886415362f6a0c82412a60032100047f8c8439c210c420127f2ab00652170423333d61a9013b16e46e150e586c11ee0fb595024143d171) (cond (Nat.blt j 12) 0x4c8ca91a9a14a986c153b36113b36b3f553e26607d07c0141793f337a1fc3f4954321907950c86413e02eb5ab458894d99e8029d84c15fb432a61b059dcfa5af8fab69fd52c1742a61b0446be56f4e467e4e20d89c2e5d0a015b756337e6254a82f543f32a2eb4ea5362e85715ff570019c14dd39d2a4ca405ff5b50c974280481822e55fb3fc5fd4e443743800b9c320c8201732a61b072369ce8101cc97d65b04af96d804af5ea4b543001aa19ac1bdb84017978190842011e8094210804310842010043213042a40310c8410032102058acaa4ad056a1eda65290401d94901438652a04aecc841886fc04fb2a963f5e11fc2a763e2bb33e3200e00e11c1e1a9d4bd7ac22ef0f227d23c4b13b7381fc1b8ac41f81bc1f41c402e22e3eda752904b943210c201c8da74a05d0e986c1014c8dd7fb594a41660b94d62b04bf212e94a8118b94ca4aeee5758ac12a72bd0cb954805d0e586c15e42bd5e6975a61b0404ef2e12fd2e226f22e62d2e33a93250e98ac12f40fc4bc00a974504d996ece0edc84806132e4a81000150844133fb698a41feda61907fb6982414641e52b86276662a422d2b92662253275212e9279952a60b04dfc2e98bcbccbb0bd2e5f596c1 0x1679e64321905a8968d6bc4732137136c8d753a041e92c14c9842c14ad6697202bf002fd684af95f9bbd69d6c96a8066e5a26b15aa2bd37657d6ae0d6bd6fdbb96c56a5698ca5906815bf3f601cb16d01d003b65d411fb5ff0d9a16e5512f622c8d752a0529c046f6f352b4a6007c0f0f97285b0137dc87649059acce8acc38573cba46dc86725602bc67067e0d5edaa81a9d6990a813f217540066a26f95ba62a07f699024126e839520a0549d90281019abb65d52416003699141fda641904bcc1d90420146142c5b90f7972a41b0438c00a90aa5632fa754a62b058cd9e4fb4aec6a4ef0035909416caacf9325f592c153066163b63f0ad6673b463d66983ba42a0569c7f7b69086416b51fb670cb9da4b059ac2b0af8afc2acdc005f91686e62e5419f84c03a09b4aa45bcea0ea43b81a42b49a150e98ac13262af36b12b2fb953a62b04623b85ba62a04af88eceb469d0808f0298ab98d18a42942dcce0a96a5fd96c11710db9738042152b86375002f95d42d42dc05601c20bd6ec57406720cd0588a84ff02d82cc2d0057c3bfedaf65b05aaae36952813700d8d0daa5d698ac10af2be3f8018c01e98f89f01accbccb8027e32862a2ff07c6e63263a3577)) (cond (Nat.blt j 15) (cond (Nat.blt j 14) 0x125ddc74b4018e51d115697672cf854d8ef97895f9591d069009741304277574f8400d96438052c0036594c1c96da5b0403b59541feda519052b9d2e94681b94d51b05dadda803e1395cc02e584c100a951304fd0ed96c9da9d9c9dbfb6d8641fedba190590ae86c1768000372e4417357ae7afa96421904036590c156287ed96a054fd4c8036d90c10cb6438046732951b05ced90a81fed951904cfadf65528100e993ece8d4a5e983590420136592946c174b651a05dcb2db696c100369842010b20b35e172ba61a05d6e9868132ba61a051e032dc82013784784f00b174ba61a0401d0808115cfccf8c891a821d04201761571272f690e815341d3b51c5cee986812401ee6ae2f7dcba549057a0029905412f6cbda53a05db832cc82016ea46b00a651504029945c10873108054adcee946814e300036a584167600fda65041ad38478c029d5141eda754905b9941f10086326051a4fc07c4218842014690f31129820e90ea5a25ba6732e85a86b96a37376745bf3fa6a163567e5bd3714bc5ea4223674e56f95eb2295ed6b063256523d004a5ce1781267c6a265aed63666be532640b0406a156f0d9753804025d4c8167d5ae6ab1dae9cf7b69906416786ec 0x15b55f3001821007654604ffcf8e950c864116a52a060890d6994c8641a95321905700eda67043b594e01201b56a41b81bc1c19d56a874365ab4331855b90be12d0770b4097b018355e70b35bb07d0b55e50ac01ee9eec27e77e807d7ea07c52707a01eec1f403b6954152700182b5ef5f7001831632060a805ec7fc4310770645be0617b779ed96d4f99ed56fc2a0182f0a201e84f060c1fed0c01d818ca42b42c43742f060756d0755fa01d9482014af656d968ad97686c1cb9da5b05954f8a54a842c173b952a04006089eb9dc93a6e5768ac1b95da1b051ace411891001826651a10b0418223989994b686c1439652a0404e853561dd036990e010608bfa99464143f46f5044203fd432610b05ffdff11b58b1880036584c17ee00e2d688036d94c11ea59486417f47a07644bb171425009752306e5b686c1434feda1090594a842c1011ddced94a815693abb7da64a040db9ea6b05691fc3ea59464101e896983d5e3fa965ba1b05a4337194ae86c15f1016d16d9dfd8b1b4e8876ba1b04000a7640054f6990c8641a74321906a50c864162653b1ea5fd52c112a5cc86415a14244345e45ae00b9732043a4de95d803e30c9732804efd256a5a75e317557f3e3) (cond (Nat.blt j 16) 0x15e2060a52a02e439c052a410a054e5042814f8060983902d8000a642307fb690a410609c182347600a921306e4b686c11438418419018c033e33f1705b853f3e13601715b90043215044d802988441feda219041e58a8cb001d50dc17eb5f2975421905fd9c943a83b01b0366d66e0ba6518052c42800399e03f818a56e5752ba1b0419d3a80150808128183356e6e411c9168024ae37006195b9818646e7012dcdbb25b686c1602d4000b964306592e86c1fedb6490418a30db653805fed96e906817fd065018ec187e062918dc18a0fa96419040060d59a904a3298ac187c062881ac187e0f5b7da65a0661d906410096413041d908201435dcb941905ccae86c173b942a055942a10b0407ff53a06081291cca506c1b94da2b0428002a504c10a059f917f5f80ce14e508281642a10b04029fe4600a965705c7bc7e0db954190403b691417f33333777ebb95d41b051b11e000da653806e76996811307b6db9610905de4006190186a0618c49ccb6592842c1754ba1b0772e84241016e6a594c24106c5eaa96541904025951415bb217a46965a41b07fb6906415e25e33f86e80cb6538041b72db692c14605f0322060f004ba5fb0054100056cd6dc06255ef (cond (Nat.blt j 17) 0x116b017a80299484171ba1bd8193e064e57b94ce58a906c1962a61b07ea5886410096213041f372e906410fa6eddcb9219054f61dae92c12386be431140299514187da64a04186f0b61c18fc24a18b215a559939cd00a6103044fc06a800a654104c2c18f94f8a6543290550ee4ac10b1cbda65a043b6d52010edb748060f2d4a81743ba2b054fd4f150e842c1b52da1b044d004bd064912f85f0083b642a042a83a42ba0f2d8a81130b62da1b040062a8abc2060f418694407fc063a53a0e27b1418b66eb0b837a0d8993b04ad3c03f54cc1c54d994e886c153600029c84c15e206e06a0fa12a12812b53c01916e063d5491495a214ec21d48601652ba0b0654ae82c1370c9da65a07276d9681fa6521905ccc0975ba2b041a8db949d48d4a804f14a6365db96219050062a0590036e634370005431204c00643250590e886c1fa643290590e842c14f3ed7fa6b043e128990ee8ac10ed753805285d76d9281725061f915432e50601009421104014187bfedba2905ac04d93b11ec7953b51f0f962ba1b056bc183e57cfa64219044d5bfc187c01ab2e5b68ec126a0096430041869208995e36e5086416683780720a14e706c00a621304e0cf9ee4b506c143347c 0x40000000f04000007c1000002f0400000fc1000005f0400001fc1000009f0400002bc100000cf04000037c1009876304021d9401000004f0400001bc100a98660772ea5a4108753080421d4c60108753280401d94d81008753204021d4d010a87538042e1d4e010c8753804361d4e010e87538043e1d4e0100a9761040372e8c100dcba50772ea1a410ba9818042ea60a010ba9838042ea612010ba98580402ea60810087630042ea14e01dca87690772e1da4100b8763040361d8c187edc6a0772e9da4100cb9800432e14e010ba7538043b72620136f00edca605b8db90cd018ec22a060e819647b6062d8bf819687a1062e0032a0c8162400feda5042f90b802a0c8c15e783ba72a052b98affb68ca4145b8c4b07063d8bec30648c2a819241bf5755e2576feda529042a86d58e00736db96519041927db9652904bcd7a04ed4e19854d6e4b546c166e4bf01bcdc857e446f0205c659690ac15785e70b15e5155b42ded9768ac1144a53fc4a8784180192e52d0c00a16fa56c315b406ec105b55d57915d97895e6596886c15690b36add768ac15c01372ae83b652a055a258a946c11a91371e15ba704e1d)))))

theorem ok : empty (outer blk 18 700 19 0 start).last = true := by decide +kernel

end CC8
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3]
  intro h hp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 18 700 19 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v855 : CC8.value h 855 = h 3 5 7 := CC8.value_turn h 3 5 7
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
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
    · revert x13
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v855]
      cases h 3 5 7 <;> decide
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
